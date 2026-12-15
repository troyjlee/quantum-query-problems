import QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts.BucketSchedule

set_option linter.style.header false

/-!
# Estimating filtered codegree sums

Keep the small codegrees using the graph before the exceptional rows were
isolated, and measure their weights in the graph after isolation. The resulting
sum underestimates the gradient. Only on active rows do we need to charge for
the terms omitted at the cutoff.
-/

namespace QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts

noncomputable section

open Finset FiveEighths

variable {V : Type} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {A B : Finset V}
variable {m s q P t ε U v : ℝ} {k L l : ℕ}

namespace Bucket

open Variance

variable {H : SimpleGraph V} [DecidableRel H.Adj] {Y : Finset V}
variable {F F' : Filter V} {x y : V → Bool} {g h η θ : ℝ}

private def truncated (H : SimpleGraph V) [DecidableRel H.Adj]
    (Y : Finset V) (h : ℝ) (i j : V) : ℝ :=
  if rowCodegree H i j < h then rowCodegree (isolate H Y) i j else 0

private theorem trunc_energy (sub : marked y ⊆ marked x) (i : V) (hθ : 0 < θ)
    (hsmall : i ∉ Y → smallEnergy H A x h i ≤ 4 * energy η θ P) :
    ∑ j ∈ A ∩ marked y, truncated H Y h i j ^ 2 ≤ 4 * energy η θ P := by
  by_cases hi : i ∈ Y
  · have empty : (isolate H Y).neighborFinset i = ∅ := eq_empty_of_forall_notMem fun j hj =>
      (((isolate H Y).mem_neighborFinset _ _).mp hj).2.1 hi
    have nn : 0 ≤ 4 * energy η θ P := by unfold energy; positivity
    simpa [truncated,rowCodegree,commonNeighbors,empty] using nn
  refine le_trans ?_ (hsmall hi)
  refine le_trans (b := ∑ j ∈ A ∩ marked y, clipped H h i j) (sum_le_sum fun j _ => ?_)
    (sum_le_sum_of_subset_of_nonneg (inter_subset_inter (Subset.refl _) sub)
      (fun j _ _ => clipped_nonneg H h i j))
  unfold truncated clipped
  split
  · exact pow_le_pow_left₀ (Nat.cast_nonneg _) (isolated_codegree_le H Y i j) 2
  · norm_num

private theorem trunc_lower (H : SimpleGraph V) [DecidableRel H.Adj]
    (Y A : Finset V) (y : V → Bool) (i : V) (h : ℝ) :
    Active.total A (truncated H Y h) y i ≤
      (coefSum (isolate H Y) i (A ∩ marked y) : ℝ) := by
  rw [coefSum,Nat.cast_sum]
  refine sum_le_sum fun j _ => ?_
  unfold truncated
  split
  · exact le_rfl
  · exact Nat.cast_nonneg _

private theorem trunc_omission (sub : marked y ⊆ marked x) (i : V) (Y : Finset V)
    (tail : ∑ j ∈ A ∩ marked x with h ≤ rowCodegree H i j, rowCodegree H i j ≤ η / P ^ 80) :
    (coefSum (isolate H Y) i (A ∩ marked y) : ℝ) -
      Active.total A (truncated H Y h) y i ≤ η / P ^ 80 := by
  rw [coefSum,Nat.cast_sum, Active.total, ← sum_sub_distrib]
  refine le_trans ?_ tail
  refine le_trans (b := ∑ j ∈ A ∩ marked y with h ≤ rowCodegree H i j, rowCodegree H i j) ?_
    (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _
      (inter_subset_inter (Subset.refl _) sub)) (fun _ _ _ => Nat.cast_nonneg _))
  rw [sum_filter]
  refine sum_le_sum fun j _ => ?_
  unfold truncated
  by_cases hj : rowCodegree H i j < h
  · rw [ite_eq_left hj,ite_eq_right (not_le.mpr hj)]
    exact sub_nonpos.mpr le_rfl
  · rw [ite_eq_right hj,ite_eq_left (not_lt.mp hj),sub_zero]
    exact isolated_codegree_le H Y i j

private theorem variance_bound (hp : 128 ≤ P) (hη : 0 < η) (hθ : 0 < θ) :
    16 * (4 * energy η θ P) ≤ sampleRate P θ * (η / P ^ 40) ^ 2 := by
  have hp1 : 1 ≤ P := by linarith
  unfold energy sampleRate
  field_simp
  have h : 64 ≤ P ^ 290 := (by linarith : (64 : ℝ) ≤ P).trans (le_self_pow₀ hp1 (by decide))
  linarith only [h]

private theorem trunc_accuracy (hp : 128 ≤ P) (hη : 0 < η) :
    η / P ^ 40 + η / P ^ 80 ≤ accuracy η P := by
  have hp1 : 1 ≤ P := by linarith
  calc
    _ ≤ η / P ^ 40 + η / P ^ 40 := by gcongr; norm_num
    _ = (2 * η) / P ^ 40 := by ring
    _ ≤ _ := by
      unfold accuracy
      field_simp
      exact (by linarith : (2 : ℝ) ≤ P).trans (le_self_pow₀ hp1 (by decide))

private theorem accurate_of_total (hp : 128 ≤ P) (hη : 0 < η)
    (sub : marked y ⊆ marked x) (w : V → ℝ)
    (err : ∀ i ∈ A, |w i - Active.total A (truncated H Y h) y i| ≤ η / P ^ 40)
    (tail : ∀ i ∈ A, y i = true →
      ∑ j ∈ A ∩ marked x with h ≤ rowCodegree H i j, rowCodegree H i j ≤ η / P ^ 80) :
    ActiveVolume.Accurate (isolate H Y) A (accuracy η P) w y := by
  have bound := trunc_accuracy hp hη
  constructor
  · intro i hi
    have ht := trunc_lower H Y A y i h
    exact (sub_le_sub_left ht _).trans (((abs_le.mp (err i hi)).2).trans
      ((le_add_of_nonneg_right (by positivity)).trans bound))
  · intro i hi
    obtain ⟨ha,hy⟩ := mem_inter.mp hi
    have ht := trunc_omission sub i Y (tail i ha (mem_filter.mp hy).2)
    linarith only [bound,ht,(abs_le.mp (err i ha)).1]

open Classical in
/-- Linear sampling gives an asymmetric estimate. The omitted mass matters
only on an active label, so unmarked rows need no tail promise. -/
theorem Frame.estimate (c : Frame G A B F k P m s t g v U)
    (o : Overhead (Fintype.card V) P ε 400 L l) (hk : 4100 ≤ k)
    {H : SimpleGraph V} [DecidableRel H.Adj] (_sub : H ≤ G) (Y : Finset V)
    {F' : Filter V} (val : Valid F' B (carried U P (ActiveVolume.cost A.card B.card t))) :
    ∃ w : Samples V (repeats L l) → V → ℝ,
      Procedure ((2 * repeats L l + 1) * Active.sampleBudget A.card (marks A.card s P)
        (sampleRate P (A.card * s / t)) (carried U P (ActiveVolume.cost A.card B.card t))) ε
        (fun x => ((A ∩ marked x).card : ℝ) ≤ marks A.card s P ∧
          (∀ i ∈ A, i ∉ Y →
            smallEnergy H A x (2 * ActiveVolume.tolerance A.card B.card m s t g /
              (A.card * s / t)) i ≤
              4 * energy (ActiveVolume.tolerance A.card B.card m s t g) (A.card * s / t) P) ∧
          (∀ i ∈ A, F' x i = true →
             ∑ j ∈ A ∩ marked x with 2 * ActiveVolume.tolerance A.card B.card m s t g /
                  (A.card * s / t) ≤ rowCodegree H i j,
                  rowCodegree H i j ≤ ActiveVolume.tolerance A.card B.card m s t g / P ^ 80))
        (fun x out => ActiveVolume.Accurate (isolate H Y) A
          (accuracy (ActiveVolume.tolerance A.card B.card m s t g) P) (w out) (F' x)) := by
  have hη := c.tol_pos
  have hθ := c.theta_pos
  have hp := o.pos
  have hs := c.dense.hs
  have ha := c.dense.ha
  have hU := c.positive
  have hZ := c.cost_one
  let h := 2 * ActiveVolume.tolerance A.card B.card m s t g / (A.card * s / t)
  let W := truncated H Y h
  have hρ : 0 < sampleRate P (A.card * s / t) := by unfold sampleRate; positivity
  have hρ' : sampleRate P (A.card * s / t) ≤ 1 := (div_le_one hθ).mpr (c.theta_large o.one hk)
  have marked_sub : ∀ x, marked (F' x) ⊆ marked x :=
    fun x i hi => mem_filter.mpr ⟨mem_univ _,val.2.1 x i (mem_filter.mp hi).2⟩
  obtain ⟨d⟩ := val.1
  have est := Active.estimate_linear d (by unfold carried; positivity) val.2.1 o ha
    (by unfold marks; positivity : 0 < marks A.card s P) hρ hρ'
    (by positivity : 0 < ActiveVolume.tolerance A.card B.card m s t g / P ^ 40) W
  refine ⟨fun out => readMedian (Active.linear W (sampleRate P (A.card * s / t))) out,
    est.weaken ?_ ?_ le_rfl le_rfl⟩
  · intro x hx
    refine ⟨hx.1,fun i hi => ?_⟩
    exact (mul_le_mul_of_nonneg_left (trunc_energy (marked_sub x) i hθ (hx.2.1 i hi))
      (by norm_num : (0 : ℝ) ≤ 16)).trans (variance_bound o.large hη hθ)
  · intro x hx out hw
    exact accurate_of_total o.large hη (marked_sub x) _ hw hx.2.2

end Bucket

end

end QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts
