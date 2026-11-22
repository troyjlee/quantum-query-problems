import QuantumQueryProblems.MinimumSTCut.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Cut costs for a split clique or matching

These finite-sum lemmas are independent of the placement and ordering of the gadget's labels.
-/

namespace QuantumQueryProblems.MinimumSTCut.Lower

open Finset MinimumCut

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I]
variable (G : WGraph V) {S : Finset V}

theorem rectangle_le_cutWeight {A B : Finset V} (hA : A ⊆ S) (hB : B ⊆ Sᶜ) :
    ∑ u ∈ A, ∑ v ∈ B, G.w u v ≤ cutWeight G S := by
  unfold cutWeight
  calc
    ∑ u ∈ A, ∑ v ∈ B, G.w u v ≤ ∑ u ∈ A, ∑ v ∈ Sᶜ, G.w u v :=
      sum_le_sum fun u _ => sum_le_sum_of_subset_of_nonneg hB fun v _ _ => G.nonneg u v
    _ ≤ ∑ u ∈ S, ∑ v ∈ Sᶜ, G.w u v :=
      sum_le_sum_of_subset_of_nonneg hA fun u _ _ => sum_nonneg fun v _ => G.nonneg u v

/-- Splitting a size-`q` clique of weight `W` costs at least `(q - 1) * W`. -/
theorem cutWeight_ge_of_clique_split (f : I ↪ V) {W : ℚ} (hW : 0 ≤ W)
    (hclique : ∀ i j, i ≠ j → G.w (f i) (f j) = W)
    {i j : I} (hi : f i ∈ S) (hj : f j ∉ S) :
    ((Fintype.card I : ℚ) - 1) * W ≤ cutWeight G S := by
  classical
  set A := (univ.map f).filter (· ∈ S)
  set B := (univ.map f).filter (· ∉ S)
  have hA : A ⊆ S := fun _ hu => (mem_filter.1 hu).2
  have hB : B ⊆ Sᶜ := fun _ hu => mem_compl.2 (mem_filter.1 hu).2
  have hsum := rectangle_le_cutWeight G hA hB
  have hrect : ∑ u ∈ A, ∑ v ∈ B, G.w u v = A.card * B.card * W := by
    have h : ∀ u ∈ A, ∀ v ∈ B, G.w u v = W := by
      intro u hu v hv
      obtain ⟨i', -, rfl⟩ := mem_map.mp (mem_filter.mp hu).1
      obtain ⟨j', -, rfl⟩ := mem_map.mp (mem_filter.mp hv).1
      exact hclique i' j' (fun h => (mem_compl.mp (hB hv)) (h ▸ hA hu))
    rw [sum_congr rfl fun u hu => sum_congr rfl fun v hv => h u hu v hv]
    simp only [sum_const, nsmul_eq_mul]
    ring
  have hcard : A.card + B.card = Fintype.card I := by
    rw [show A = (univ.map f).filter (· ∈ S) from rfl,
        show B = (univ.map f).filter (· ∉ S) from rfl,
        card_filter_add_card_filter_not]
    simp
  have hposA : 1 ≤ A.card := card_pos.mpr ⟨f i, mem_filter.mpr
    ⟨mem_map.mpr ⟨i, mem_univ _, rfl⟩, hi⟩⟩
  have hposB : 1 ≤ B.card := card_pos.mpr ⟨f j, mem_filter.mpr
    ⟨mem_map.mpr ⟨j, mem_univ _, rfl⟩, hj⟩⟩
  have hcount : (Fintype.card I : ℚ) - 1 ≤ A.card * B.card := by
    have hcard' : (A.card : ℚ) + B.card = Fintype.card I := by exact_mod_cast hcard
    have ha : (1 : ℚ) ≤ A.card := by exact_mod_cast hposA
    have hb : (1 : ℚ) ≤ B.card := by exact_mod_cast hposB
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]
  rw [hrect] at hsum
  exact (mul_le_mul_of_nonneg_right hcount hW).trans hsum

/-- If a cut puts the endpoints of every edge in a fixed matching on opposite sides,
it pays at least the sum of the matching weights. -/
theorem sum_matching_le_cutWeight (f : I ↪ V) (g : I → V)
    (hf : ∀ i, f i ∈ S) (hg : ∀ i, g i ∉ S) :
    ∑ i, G.w (f i) (g i) ≤ cutWeight G S := by
  classical
  have ha : Finset.univ.map f ⊆ S := by
    intro u hu
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hu
    exact hf i
  have hrect := rectangle_le_cutWeight G ha (show Sᶜ ⊆ Sᶜ from fun _ h => h)
  rw [Finset.sum_map] at hrect
  refine (Finset.sum_le_sum fun i _ => ?_).trans hrect
  exact Finset.single_le_sum (fun v _ => G.nonneg (f i) v) (Finset.mem_compl.mpr (hg i))

end QuantumQueryProblems.MinimumSTCut.Lower
