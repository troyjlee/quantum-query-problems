import QuantumQueryProblems.ImageSize.Lower.Obstruction
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

set_option linter.style.header false

/-! # Integer nodes for the threshold dual

Take a grid of spacing 32 about the threshold and add its two immediate
neighbors. Reflection and annihilation of the constants determine the exact
threshold correlation. The two added factors improve the decay of the
normalized grid weights by a quadratic factor.
-/

namespace QuantumQueryProblems.ImageSize.Lower

open Finset

noncomputable section

variable {k s i : ℕ}

private def gridPoint (k s i : ℕ) : ℕ := k - 32 * s + 32 * i

private def grid (k s : ℕ) : Finset ℕ := (range (2 * s + 1)).image (gridPoint k s)

/-- The integer nodes of Section 4, with `s` grid points on each side of the
center and two extra nodes at unit distance. -/
def thresholdNodes (k s : ℕ) : Finset ℕ := insert (k - 1) (insert (k + 1) (grid k s))

private theorem gridPoint_injective (k s : ℕ) : Function.Injective (gridPoint k s) := by
  intro i j h
  unfold gridPoint at h
  omega

private theorem right_notMem_grid (hs : 64 * s ≤ k) : k + 1 ∉ grid k s := by
  simp only [grid, mem_image, mem_range, gridPoint]
  omega

private theorem left_notMem_grid (hk : 1 ≤ k) (hs : 64 * s ≤ k) : k - 1 ∉ grid k s := by
  simp only [grid, mem_image, mem_range, gridPoint]
  omega

private theorem left_notMem_insert (hk : 1 ≤ k) (hs : 64 * s ≤ k) :
    k - 1 ∉ insert (k + 1) (grid k s) := by
  simp only [mem_insert, left_notMem_grid hk hs, or_false]
  omega

/-- The prescribed nodes are all distinct, including the two unit offsets. -/
theorem card_thresholdNodes (hk : 1 ≤ k) (hs : 64 * s ≤ k) :
    (thresholdNodes k s).card = 2 * s + 3 := by
  rw [thresholdNodes, card_insert_of_notMem (left_notMem_insert hk hs),
    card_insert_of_notMem (right_notMem_grid hs), grid,
    card_image_of_injective _ (gridPoint_injective k s), card_range]

/-- Every node lies inside the range where the centered estimates apply. -/
theorem thresholdNodes_bounds (hk : 1 ≤ k) (hs : 64 * s ≤ k) (hi : i ∈ thresholdNodes k s) :
    k / 2 ≤ i ∧ i ≤ 2 * k := by
  simp only [thresholdNodes, mem_insert, grid, mem_image, mem_range, gridPoint] at hi
  rcases hi with hi | hi | ⟨j, hj, he⟩ <;> omega

private theorem reflection_mem (hk : 1 ≤ k) (hs : 64 * s ≤ k) (hi : i ∈ thresholdNodes k s) :
    2 * k - i ∈ thresholdNodes k s := by
  simp only [thresholdNodes, mem_insert, grid, mem_image, mem_range, gridPoint] at hi ⊢
  rcases hi with hi | hi | ⟨j, hj, he⟩
  · right; left; omega
  · left; omega
  · right; right
    exact ⟨2 * s - j, by omega, by omega⟩

/-- The weights at opposite points are equal. -/
theorem thresholdNodes_reflect (hk : 1 ≤ k) (hs : 64 * s ≤ k) (hi : i ∈ thresholdNodes k s) :
    dualWeight (thresholdNodes k s) k (2 * k - i) = dualWeight (thresholdNodes k s) k i := by
  let H := thresholdNodes k s
  have hb (j : ℕ) (hj : j ∈ H) : j ≤ 2 * k := (thresholdNodes_bounds hk hs hj).2
  have hi' := hb i hi
  have he : Even (H.erase i).card := by
    rw [card_erase_of_mem hi, card_thresholdNodes hk hs]
    exact ⟨s + 1, by omega⟩
  unfold dualWeight
  congr 1
  symm
  calc
    _ = ∏ j ∈ H.erase i, -((i : ℝ) - j) := by rw [prod_neg, he.neg_one_pow, one_mul]
    _ = _ := by
      refine prod_bij (fun j _ => 2 * k - j) ?_ ?_ ?_ ?_
      · intro j hj
        obtain ⟨hj₁, hj₂⟩ := mem_erase.mp hj
        have := hb j hj₂
        exact mem_erase.mpr ⟨by omega, reflection_mem hk hs hj₂⟩
      · intro a ha b hb' heq
        have ha₁ := hb a (mem_erase.mp ha).2
        have hb₁ := hb b (mem_erase.mp hb').2
        omega
      · intro j hj
        obtain ⟨hj₁, hj₂⟩ := mem_erase.mp hj
        have := hb j hj₂
        exact ⟨2 * k - j, mem_erase.mpr ⟨by omega, reflection_mem hk hs hj₂⟩, by omega⟩
      · intro j hj
        rw [Nat.cast_sub hi', Nat.cast_sub (hb j (mem_erase.mp hj).2)]
        ring

/-- Pair the left and right grid offsets in any sum on the nodes. -/
theorem thresholdNodes_sum (hk : 1 ≤ k) (hs : 64 * s ≤ k) (f : ℕ → ℝ) :
    ∑ h ∈ thresholdNodes k s, f h =
      f (k - 1) + f (k + 1) + f k +
      ∑ j ∈ range s, (f (k - 32 * (j + 1)) + f (k + 32 * (j + 1))) := by
  have hl : ∑ i ∈ range s, f (gridPoint k s i) =
      ∑ j ∈ range s, f (k - 32 * (j + 1)) := by
    rw [← sum_range_reflect (fun i => f (gridPoint k s i)) s]
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    unfold gridPoint
    congr 1
    omega
  have hr : ∑ i ∈ range (s + 1), f (gridPoint k s (s + i)) =
      (∑ j ∈ range s, f (k + 32 * (j + 1))) + f k := by
    rw [sum_range_succ']
    have hg (i : ℕ) : gridPoint k s (s + i) = k + 32 * i := by unfold gridPoint; omega
    simp only [hg, add_zero, show gridPoint k s s = k by unfold gridPoint; omega]
  rw [thresholdNodes, sum_insert (left_notMem_insert hk hs), sum_insert (right_notMem_grid hs),
    grid, sum_image (gridPoint_injective k s).injOn, show 2 * s + 1 = s + (s + 1) by omega,
    sum_range_add, hl, hr, sum_add_distrib]
  ring

/-- The weights at the unit offsets coincide. -/
theorem thresholdNodes_unit (hk : 1 ≤ k) (hs : 64 * s ≤ k) :
    dualWeight (thresholdNodes k s) k (k - 1) = dualWeight (thresholdNodes k s) k (k + 1) := by
  have h := thresholdNodes_reflect hk hs (i := k + 1) (by simp [thresholdNodes])
  rwa [show 2 * k - (k + 1) = k - 1 by omega] at h

/-- The weights on every reflected grid pair coincide. -/
theorem thresholdNodes_offset (hk : 1 ≤ k) (hs : 64 * s ≤ k) {j : ℕ} (hj : j ∈ range s) :
    dualWeight (thresholdNodes k s) k (k - 32 * (j + 1)) =
      dualWeight (thresholdNodes k s) k (k + 32 * (j + 1)) := by
  have hj' := mem_range.mp hj
  have hm : k + 32 * (j + 1) ∈ thresholdNodes k s := by
    simp only [thresholdNodes, mem_insert, grid, mem_image, mem_range, gridPoint]
    exact Or.inr (Or.inr ⟨s + (j + 1), by omega, by omega⟩)
  have h := thresholdNodes_reflect hk hs hm
  rwa [show 2 * k - (k + 32 * (j + 1)) = k - 32 * (j + 1) by omega] at h

/-- The weights annihilate constants. -/
theorem thresholdNodes_sum_zero (hk : 1 ≤ k) (hs : 64 * s ≤ k) :
    ∑ h ∈ thresholdNodes k s, dualWeight (thresholdNodes k s) k h = 0 := by
  have hc := card_thresholdNodes hk hs
  simpa using sum_dualWeight_eval_eq_zero (thresholdNodes k s) k 1
    (by rw [Polynomial.natDegree_one, hc]; omega)


/-- Every right half carries total signed weight minus one half. -/
theorem thresholdNodes_right_sum (hk : 1 ≤ k) (hs : 64 * s ≤ k) :
    dualWeight (thresholdNodes k s) k (k + 1) +
      ∑ j ∈ range s, dualWeight (thresholdNodes k s) k (k + 32 * (j + 1)) = -1 / 2 := by
  let w := dualWeight (thresholdNodes k s) k
  have hsum := thresholdNodes_sum_zero hk hs
  have htail : ∑ j ∈ range s, (w (k - 32 * (j + 1)) + w (k + 32 * (j + 1))) =
      2 * ∑ j ∈ range s, w (k + 32 * (j + 1)) := by
    rw [mul_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [show w (k - 32 * (j + 1)) = w (k + 32 * (j + 1)) from thresholdNodes_offset hk hs hj]
    ring
  rw [thresholdNodes_sum hk hs, thresholdNodes_unit hk hs, dualWeight_self, htail] at hsum
  change w (k + 1) + ∑ j ∈ range s, w (k + 32 * (j + 1)) = -1 / 2
  linarith

/-- The threshold has exact correlation `1/2` with the normalized dual. -/
theorem thresholdNodes_correlation (hk : 1 ≤ k) (hs : 64 * s ≤ k) :
    (∑ h ∈ thresholdNodes k s,
      dualWeight (thresholdNodes k s) k h * (if h ≤ k then (1 : ℝ) else 0)) = 1 / 2 := by
  let w := dualWeight (thresholdNodes k s) k
  rw [thresholdNodes_sum hk hs, thresholdNodes_unit hk hs, dualWeight_self]
  simp only [Nat.sub_le, ite_true, Nat.not_succ_le_self, ite_false, mul_zero, mul_one,
    le_refl, add_zero]
  have hsum : (∑ j ∈ range s, (w (k - 32 * (j + 1)) +
      w (k + 32 * (j + 1)) * (if k + 32 * (j + 1) ≤ k then (1 : ℝ) else 0))) =
      ∑ j ∈ range s, w (k + 32 * (j + 1)) := by
    refine sum_congr rfl fun j hj => ?_
    rw [ite_eq_right (by omega), mul_zero, add_zero]
    exact thresholdNodes_offset hk hs hj
  rw [hsum]
  have hu := thresholdNodes_right_sum hk hs
  dsimp only [w]
  linarith

private theorem abs_prod_sub_index {n i : ℕ} (hi : i ≤ n) :
    |∏ j ∈ (range (n + 1)).erase i, ((i : ℝ) - j)| =
      (i.factorial : ℝ) * (n - i).factorial := by
  have hun : (range (n + 1)).erase i = range i ∪ Ico (i + 1) (n + 1) := by
    ext j
    simp only [mem_erase, mem_range, mem_union, mem_Ico]
    omega
  have hdis : Disjoint (range i) (Ico (i + 1) (n + 1)) := by
    rw [disjoint_left]
    intro j hj hh
    have := mem_range.mp hj
    have := (mem_Ico.mp hh).1
    omega
  rw [abs_prod, hun, prod_union hdis]
  congr 1
  · rw [← prod_range_reflect (fun j => |(i : ℝ) - j|) i, Nat.factorial_eq_prod_range_add_one,
      Nat.cast_prod]
    refine prod_congr rfl fun j hj => ?_
    have := mem_range.mp hj
    rw [← Nat.cast_sub (by omega : i - 1 - j ≤ i), abs_of_nonneg (Nat.cast_nonneg _),
      show i - (i - 1 - j) = j + 1 by omega]
  · rw [prod_Ico_eq_prod_range, Nat.add_sub_add_right, Nat.factorial_eq_prod_range_add_one,
      Nat.cast_prod]
    refine prod_congr rfl fun j _ => ?_
    rw [abs_sub_comm, ← Nat.cast_sub (by omega : i ≤ i + 1 + j),
      abs_of_nonneg (Nat.cast_nonneg _), show i + 1 + j - i = j + 1 by omega]

private theorem abs_prod_grid (k : ℕ) (hi : i ≤ 2 * s) :
    |∏ x ∈ (grid k s).erase (gridPoint k s i), ((gridPoint k s i : ℝ) - x)| =
      (32 : ℝ) ^ (2 * s) * ((i.factorial : ℝ) * (2 * s - i).factorial) := by
  rw [grid, ← image_erase (gridPoint_injective k s), prod_image (gridPoint_injective k s).injOn]
  have hsub (j : ℕ) : (gridPoint k s i : ℝ) - gridPoint k s j = 32 * ((i : ℝ) - j) := by
    unfold gridPoint
    push_cast
    ring
  simp_rw [hsub]
  rw [prod_mul_distrib, prod_const, card_erase_of_mem (mem_range.mpr (by omega)),
    card_range, Nat.add_sub_cancel, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 32 ^ (2 * s)),
    abs_prod_sub_index hi]


private theorem abs_prod_nodes_grid (hk : 1 ≤ k) (hs : 64 * s ≤ k)
    {x : ℕ} (hi : i ≤ 2 * s) (hx : x = gridPoint k s i) :
    |∏ j ∈ (thresholdNodes k s).erase x, ((x : ℝ) - j)| =
      |(x : ℝ) - (k - 1 : ℕ)| * (|(x : ℝ) - (k + 1 : ℕ)| *
        (32 ^ (2 * s) * ((i.factorial : ℝ) * (2 * s - i).factorial))) := by
  have hmem : x ∈ grid k s := mem_image.mpr ⟨i, mem_range.mpr (by omega), hx.symm⟩
  have hne₁ : k - 1 ≠ x := fun he => left_notMem_grid hk hs (he.symm ▸ hmem)
  have hne₂ : k + 1 ≠ x := fun he => right_notMem_grid hs (he.symm ▸ hmem)
  have hleft : k - 1 ∉ insert (k + 1) ((grid k s).erase x) := by
    intro h
    rcases mem_insert.mp h with h | h
    · omega
    · exact left_notMem_grid hk hs (mem_erase.mp h).2
  have hright : k + 1 ∉ (grid k s).erase x :=
    fun h => right_notMem_grid hs (mem_erase.mp h).2
  rw [thresholdNodes, erase_insert_of_ne hne₁, erase_insert_of_ne hne₂, prod_insert hleft,
    prod_insert hright, abs_mul, abs_mul, hx, abs_prod_grid k hi]

/-- The exact absolute grid weight away from the three central points. -/
theorem thresholdNodes_abs_offset (hk : 1 ≤ k) (hs : 64 * s ≤ k)
    {j : ℕ} (hj : 1 ≤ j) (hjs : j ≤ s) :
    |dualWeight (thresholdNodes k s) k (k + 32 * j)| =
      ((s.factorial : ℝ) * s.factorial) /
        (((32 * (j : ℝ)) ^ 2 - 1) * ((s + j).factorial * ((s - j).factorial : ℝ))) := by
  have h₀ : k = gridPoint k s s := by unfold gridPoint; omega
  have h₁ : k + 32 * j = gridPoint k s (s + j) := by unfold gridPoint; omega
  rw [dualWeight, abs_div, abs_prod_nodes_grid hk hs (show s ≤ 2 * s by omega) h₀,
    abs_prod_nodes_grid hk hs (show s + j ≤ 2 * s by omega) h₁,
    show 2 * s - s = s by omega, show 2 * s - (s + j) = s - j by omega,
    Nat.cast_sub hk, Nat.cast_one, Nat.cast_add, Nat.cast_one, Nat.cast_add,
    Nat.cast_mul, Nat.cast_ofNat]
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  rw [abs_of_nonneg (by linarith : 0 ≤ (k : ℝ) - (k - 1)),
    abs_of_nonpos (by linarith : (k : ℝ) - (k + 1) ≤ 0),
    abs_of_nonneg (by linarith : 0 ≤ (k : ℝ) + 32 * j - (k - 1)),
    abs_of_nonneg (by linarith : 0 ≤ (k : ℝ) + 32 * j - (k + 1))]
  conv_rhs =>
    rw [← mul_div_mul_left _ _ (show (32 : ℝ) ^ (2 * s) ≠ 0 by positivity)]
  congr 1 <;> ring

private theorem factorial_middle_le {j : ℕ} (hj : j ≤ s) :
    s.factorial * s.factorial ≤ (s + j).factorial * (s - j).factorial := by
  have h₁ := Nat.factorial_mul_ascFactorial (s - j) j
  rw [Nat.sub_add_cancel hj] at h₁
  calc
    _ = ((s - j).factorial * (s - j + 1).ascFactorial j) * s.factorial := by rw [h₁]
    _ ≤ ((s - j).factorial * (s + 1).ascFactorial j) * s.factorial := by
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.ascFactorial_le j (by omega)))
    _ = _ := by rw [← Nat.factorial_mul_ascFactorial s j]; ring

/-- Each noncentral positive-offset grid weight is bounded by a telescoping
difference. -/
theorem thresholdNodes_offset_le (hk : 1 ≤ k) (hs : 64 * s ≤ k) {j : ℕ} (hj : j ∈ range s) :
    |dualWeight (thresholdNodes k s) k (k + 32 * (j + 1))| ≤
      (1 / 4) * (1 / ((j : ℝ) + 1) - 1 / (j + 1 + 1)) := by
  have hjs := mem_range.mp hj
  have hf : (s.factorial : ℝ) * s.factorial ≤
      (s + (j + 1)).factorial * ((s - (j + 1)).factorial : ℝ) := by
    exact_mod_cast factorial_middle_le (show j + 1 ≤ s by omega)
  have hpos : 0 < (32 * ((j : ℝ) + 1)) ^ 2 - 1 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) j]
  rw [thresholdNodes_abs_offset hk hs (by omega) (by omega), Nat.cast_add j 1, Nat.cast_one]
  refine (div_le_div_of_nonneg_right hf (by positivity)).trans ?_
  rw [mul_comm ((32 * ((j : ℝ) + 1)) ^ 2 - 1), div_mul_eq_div_div, div_self (by positivity)]
  field_simp
  rw [← mul_pow, div_le_iff₀ hpos]
  nlinarith [Nat.cast_nonneg (α := ℝ) j]


/-- The positive side of the grid, omitting the unit offset, has small
absolute weight uniformly in the number of nodes. -/
theorem thresholdNodes_tail_le (hk : 1 ≤ k) (hs : 64 * s ≤ k) :
    ∑ j ∈ range s, |dualWeight (thresholdNodes k s) k (k + 32 * (j + 1))| ≤ 1 / 4 := by
  refine (sum_le_sum (s := range s) (fun _ hj => thresholdNodes_offset_le hk hs hj)).trans ?_
  have h := sum_range_sub' (fun j : ℕ => 1 / ((j : ℝ) + 1)) s
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_add, div_one] at h
  rw [← mul_sum, h]
  linarith [show 0 ≤ 1 / ((s : ℝ) + 1) by positivity]

/-- Annihilation of constants controls the two unit offsets by the tail
estimate, giving a uniform bound on the full absolute weight. -/
theorem thresholdNodes_abs_sum_le (hk : 1 ≤ k) (hs : 64 * s ≤ k) :
    ∑ h ∈ thresholdNodes k s, |dualWeight (thresholdNodes k s) k h| ≤ 3 := by
  let w := dualWeight (thresholdNodes k s) k
  have htail : ∑ j ∈ range s, |w (k + 32 * (j + 1))| ≤ 1 / 4 := thresholdNodes_tail_le hk hs
  have hall : |∑ j ∈ range s, w (k + 32 * (j + 1))| ≤ 1 / 4 :=
    (abs_sum_le_sum_abs ..).trans htail
  have hunit : |w (k + 1)| ≤ 3 / 4 := by
    have hu : w (k + 1) + ∑ j ∈ range s, w (k + 32 * (j + 1)) = -1 / 2 :=
      thresholdNodes_right_sum hk hs
    rw [abs_le] at hall ⊢
    constructor <;> linarith
  have hpair : ∑ j ∈ range s, (|w (k - 32 * (j + 1))| + |w (k + 32 * (j + 1))|) =
      2 * ∑ j ∈ range s, |w (k + 32 * (j + 1))| := by
    rw [mul_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [show w (k - 32 * (j + 1)) = w (k + 32 * (j + 1)) from thresholdNodes_offset hk hs hj]
    ring
  change ∑ h ∈ thresholdNodes k s, |w h| ≤ 3
  rw [thresholdNodes_sum hk hs,
    show w (k - 1) = w (k + 1) from thresholdNodes_unit hk hs,
    show w k = 1 from dualWeight_self _ _, abs_one, hpair]
  linarith

/-- Integer stencil for a threshold at any positive center. One family of
nodes certifies the cardinality, admissible range, absolute mass and exact
correlation used in the finite lower bound. -/
theorem exists_threshold_nodes (k : ℕ) (hk : 1 ≤ k) :
    ∃ (q : ℕ) (nodes : Finset ℕ),
      0 < q ∧ k + 1 ≤ 32 * q ∧ q ≤ 2 * (k + 1) ∧ q + 1 = nodes.card ∧
      (∀ h ∈ nodes, k / 2 ≤ h ∧ h ≤ 2 * (k + 1)) ∧
      (∑ h ∈ nodes, |dualWeight nodes k h|) ≤ 3 ∧
      (∑ h ∈ nodes, dualWeight nodes k h * (if h ≤ k then (1 : ℝ) else 0)) = 1 / 2 := by
  let s := k / 64
  have hs : 64 * s ≤ k := by unfold s; omega
  refine ⟨2 * s + 2, thresholdNodes k s, by omega, ?_, by omega, ?_, ?_,
    thresholdNodes_abs_sum_le hk hs, thresholdNodes_correlation hk hs⟩
  · unfold s
    omega
  · rw [card_thresholdNodes hk hs]
  · intro h hh
    obtain ⟨hl, hu⟩ := thresholdNodes_bounds hk hs hh
    exact ⟨hl, by omega⟩

end
end QuantumQueryProblems.ImageSize.Lower
