import QuantumQueryProblems.GraphCollision.Upper.FiveEighths.Split
import QuantumQueryProblems.GraphCollision.Upper.FiveEighths.RectanglesBounds

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Locating exceptional rows by simultaneous weighted estimates

The weights are squared codegrees clipped to zero above a threshold. In the proof
only, divide each row by `1 + Z / F`, where `Z` is its marked sum. The normalized
second moment is then at most `h² F`. This gives a single fixed query program for
all rows, even those with arbitrarily large marked sum.
-/

namespace QuantumQueryProblems.GraphCollision.Upper.FiveEighths

open Finset


open QuantumQueryComplexity

variable {V : Type} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V)
variable {h F δ R ε E : ℝ}

/-- The contribution below the truncation threshold. -/
noncomputable def clipped (h : ℝ) (u w : V) : ℝ :=
  if rowCodegree G u w < h then rowCodegree G u w ^ 2 else 0

noncomputable def smallEnergy (x : V → Bool) (h : ℝ) (u : V) :=
  ∑ w ∈ A ∩ marked x, clipped G h u w

theorem clipped_nonneg (h : ℝ) (u w : V) : 0 ≤ clipped G h u w := by
  unfold clipped
  split <;> positivity

theorem smallEnergy_nonneg (x : V → Bool) (h : ℝ) (u : V) : 0 ≤ smallEnergy G A x h u :=
  sum_nonneg fun w _ => clipped_nonneg G h u w

theorem scaled_split (x : V → Bool) (u : V) (h : ℝ) (hF : 0 < F) (hδ : 0 ≤ δ) :
    WeightedRowSplit (clipped G h) A x δ (h ^ 2 * F) u (1 + smallEnergy G A x h u / F) := by
  let Z := smallEnergy G A x h u
  have hZ : 0 ≤ Z := smallEnergy_nonneg G A x h u
  let r := 1 + Z / F
  have hr : 0 < r := by unfold r; positivity
  refine ⟨hr,clipped_nonneg G h u,∅,empty_subset _,by simpa using hδ,?_⟩
  rw [sdiff_empty]
  have hZ' : Z ≤ F * r ^ 2 := by
    have hr1 : 1 ≤ r := by unfold r; simp [div_nonneg hZ hF.le]
    calc
      _ ≤ F * r := by unfold r; field_simp; linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_self_pow₀ hr1 (by decide)) hF.le
  calc
    _ ≤ ∑ w ∈ A ∩ marked x, h ^ 2 * clipped G h u w / r ^ 2 := by
      refine sum_le_sum fun w _ => ?_
      rw [div_pow, sq (clipped _ _ _ _)]
      refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
        (clipped_nonneg G h u w)) (sq_nonneg _)
      unfold clipped
      split_ifs with hw
      · exact pow_le_pow_left₀ (by unfold rowCodegree; positivity) hw.le 2
      · exact sq_nonneg _
    _ = h ^ 2 * Z / r ^ 2 := by rw [← sum_div, ← mul_sum]; rfl
    _ ≤ _ := by
      rw [div_le_iff₀ (by positivity : 0 < r ^ 2), mul_assoc]
      exact mul_le_mul_of_nonneg_left hZ' (sq_nonneg h)

theorem smallEnergy_total (x : V → Bool) (h : ℝ)
    (hen : ∀ w ∈ A, ∑ u ∈ A, rowCodegree G w u ^ 2 ≤ E) :
    ∑ u ∈ A, smallEnergy G A x h u ≤ ((A ∩ marked x).card : ℝ) * E := by
  unfold smallEnergy
  rw [sum_comm, ← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun w hw => le_trans ?_ (hen w (mem_inter.mp hw).1)
  refine sum_le_sum fun u _ => ?_
  unfold clipped rowCodegree commonNeighbors
  rw [inter_comm (G.neighborFinset u)]
  split <;> first | exact le_rfl | positivity

theorem isolated_codegree_le (S : Finset V) (u v : V) :
    rowCodegree (isolate G S) u v ≤ rowCodegree G u v := by
  have hl : isolate G S ≤ G := fun _ _ e => e.1
  exact Nat.cast_le.mpr (card_le_card
    (inter_subset_inter (rect_neighbors_mono hl u) (rect_neighbors_mono hl v)))

theorem rowSplit_of_smallEnergy (x : V → Bool) (S : Finset V) (hF : 0 ≤ F)
    (htail : ∀ u ∈ A, ∑ w ∈ A with h ≤ rowCodegree G u w, rowCodegree G u w ≤ δ)
    (hsmall : ∀ u ∈ A, u ∉ S → smallEnergy G A x h u ≤ F) :
    ∀ u ∈ A, RowSplit (isolate G S) A x δ F u := by
  intro u hu
  let D := A.filter fun w => h ≤ rowCodegree G u w
  refine ⟨D,filter_subset _ _,?_,?_⟩
  · refine le_trans (b := ∑ w ∈ D ∩ marked x, rowCodegree G u w)
      (sum_le_sum fun w _ => isolated_codegree_le G S u w) ?_
    refine le_trans ?_ (htail u hu)
    exact sum_le_sum_of_subset_of_nonneg inter_subset_left (fun _ _ _ => by
      unfold rowCodegree
      positivity)
  · by_cases hs : u ∈ S
    · have h0 : (isolate G S).neighborFinset u = ∅ := by
        exact eq_empty_of_forall_notMem fun w hw =>
          (((isolate G S).mem_neighborFinset u w).mp hw).2.1 hs
      simpa [commonNeighbors,h0] using hF
    · refine le_trans ?_ (hsmall u hu hs)
      refine le_trans (b := ∑ w ∈ (A \ D) ∩ marked x, clipped G h u w)
        (sum_le_sum fun w hw => ?_) (sum_le_sum_of_subset_of_nonneg
          (inter_subset_inter sdiff_subset (Subset.refl _)) (fun w _ _ => clipped_nonneg G h u w))
      obtain ⟨ha,hn⟩ := mem_sdiff.mp (mem_inter.mp hw).1
      have hh : rowCodegree G u w < h := lt_of_not_ge fun h' => hn (mem_filter.mpr ⟨ha,h'⟩)
      rw [clipped, ite_eq_left hh]
      exact pow_le_pow_left₀ (by positivity) (isolated_codegree_le G S u w) 2

open Classical in
/-- A fixed experiment finds the exceptional rows. They have small cardinality and
deleting their edges supplies the row-split hypothesis of the prediction algorithm. -/
theorem exists_exceptionalRows (hh : 0 < h) (hF : 0 < F) (hE : 0 ≤ E)
    (hv : h ^ 2 * F ≤ (F / 104) ^ 2) (hε : 0 < ε)
    (hen : ∀ w ∈ A, ∑ u ∈ A, rowCodegree G w u ^ 2 ≤ E)
    (htail : ∀ u ∈ A, ∑ w ∈ A with h ≤ rowCodegree G u w, rowCodegree G u w ≤ δ) :
    ∃ (O : Type) (_ : Fintype O) (_ : DecidableEq O) (S : O → Finset V)
      (P : (V → Bool) → O → ℝ),
      Realizes (id : (V → Bool) → V → Bool)
        (sharpEstimateBudget (Fintype.card V) A.card R (h ^ 2 * F) (F / 104) ε) P ∧
      (∀ o, S o ⊆ A) ∧
      ∀ x, ((A ∩ marked x).card : ℝ) ≤ R →
        1 - ε ≤ ∑ o, if ((S o).card : ℝ) * F ≤ R * E ∧
          (∀ u ∈ A, RowSplit (isolate G (S o)) A x δ (4 * F) u) then P x o else 0 := by
  obtain ⟨O,fo,de,z,P,hP,hs⟩ := exists_weightedEstimates (clipped G h) A R
    (by positivity) (by positivity) hv hε
  let S := fun o => A.filter fun u => 2 * F < z o u
  refine ⟨O,fo,de,S,P,hP,fun _ => filter_subset _ _,fun x hc => ?_⟩
  let r := fun u => 1 + smallEnergy G A x h u / F
  refine le_trans (hs x r hc fun u _ => scaled_split G A x u h hF (by positivity)) ?_
  refine sum_le_sum fun o _ => ?_
  split_ifs with hgood hbad
  · exact le_rfl
  · exfalso
    apply hbad
    have hz (u : V) (hu : u ∈ A) :
        |z o u - smallEnergy G A x h u| ≤ (F + smallEnergy G A x h u) / 4 := by
      refine (hgood u hu).trans (le_of_eq ?_)
      unfold r smallEnergy
      field_simp
      ring
    constructor
    · calc
        _ = ∑ _u ∈ S o, F := by rw [sum_const,nsmul_eq_mul]
        _ ≤ ∑ u ∈ S o, smallEnergy G A x h u := by
          refine sum_le_sum fun u hu => ?_
          obtain ⟨ha,hz'⟩ := mem_filter.mp hu
          linarith [(abs_le.mp (hz u ha)).2]
        _ ≤ ∑ u ∈ A, smallEnergy G A x h u := sum_le_sum_of_subset_of_nonneg
          (filter_subset _ _) (fun u _ _ => smallEnergy_nonneg G A x h u)
        _ ≤ _ := (smallEnergy_total G A x h hen).trans (mul_le_mul_of_nonneg_right hc hE)
    · refine rowSplit_of_smallEnergy G A x (S o) (by positivity) htail fun u hu hn => ?_
      have hle : z o u ≤ 2 * F := le_of_not_gt fun he => hn (mem_filter.mpr ⟨hu,he⟩)
      linarith [(abs_le.mp (hz u hu)).1]
  · exact hP.nonneg x o
  · exact le_rfl

end QuantumQueryProblems.GraphCollision.Upper.FiveEighths
