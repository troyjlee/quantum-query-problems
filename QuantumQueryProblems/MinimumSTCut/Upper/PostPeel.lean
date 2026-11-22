import QuantumQueryProblems.MinimumSTCut.Upper.Bank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-!
# The small-side certificate after peeling

The residual neighbors are exactly the unknown graph neighbors outside the old
atom. The strict two-thirds test is needed only where a residual edge remains.
-/

namespace QuantumQueryProblems.MinimumSTCut.Upper

open Finset MinimumCut

variable {V : Type} [Fintype V] [DecidableEq V]

def knownNeighbors (G : WGraph V) (B : EdgeBank V) (v : V) : Finset V :=
  (G.nbrs v).filter fun u => (B.record s(u, v)).isSome

noncomputable def residualNeighbors (G : WGraph V) (B : EdgeBank V)
    (old : Partition V) (v : V) : Finset V := by
  classical
  exact (G.nbrs v).filter fun u => (B.record s(u, v)) = none ∧ old.part u ≠ old.part v

noncomputable def residualDegree (G : WGraph V) (B : EdgeBank V)
    (old : Partition V) (v : V) : ℚ :=
  ∑ u ∈ residualNeighbors G B old v, G.w v u

noncomputable def residualWeightTo (G : WGraph V) (B : EdgeBank V)
    (old : Partition V) (v : V) (X : Finset V) : ℚ :=
  ∑ u ∈ (residualNeighbors G B old v) ∩ X, G.w v u

/-- A post-peel neighborhood is covered by its banked neighbors, its residual
neighbors, and the other vertices of any legal side containing the endpoint. -/
theorem neighbors_subset_known_residual_small (G : WGraph V) (B : EdgeBank V)
    (old : Partition V) (X : Finset V) (hX : Respects old X) (v : V) (hv : v ∈ X) :
    G.nbrs v ⊆ knownNeighbors G B v ∪ (residualNeighbors G B old v ∪ X.erase v) := by
  classical
  intro u hu
  rw [mem_union, mem_union, knownNeighbors, mem_filter, residualNeighbors, mem_filter]
  cases hB : B.record s(u, v) with
  | some a => exact Or.inl ⟨hu, by simp⟩
  | none =>
    by_cases hpart : old.part u = old.part v
    · have hvpart : v ∈ old.part v := old.mem_part (mem_univ _)
      have hupart : u ∈ old.part v := hpart ▸ old.mem_part (mem_univ _)
      have hmem := old.part_mem.mpr (mem_univ v)
      have huX := ((respects_iff_pairwise old X).mp hX _ hmem v hvpart u hupart).mp hv
      have hne : u ≠ v := by
        intro he
        subst u
        simp [WGraph.nbrs, G.loopless] at hu
      exact Or.inr (Or.inr (mem_erase.mpr ⟨hne, huX⟩))
    · exact Or.inr (Or.inl ⟨hu, rfl, hpart⟩)

theorem degree_le_known_add_residual_add_small (G : WGraph V) (B : EdgeBank V)
    (old : Partition V) (X : Finset V) (hX : Respects old X) (v : V) (hv : v ∈ X) :
    G.deg v ≤ (knownNeighbors G B v).card + (residualNeighbors G B old v).card +
      (X.card - 1) := by
  calc
    G.deg v ≤ _ := card_le_card (neighbors_subset_known_residual_small G B old X hX v hv)
    _ ≤ (knownNeighbors G B v).card + ((residualNeighbors G B old v) ∪ X.erase v).card :=
      card_union_le _ _
    _ ≤ _ := by
      have h := card_union_le (residualNeighbors G B old v) (X.erase v)
      rw [card_erase_of_mem hv] at h
      omega

private theorem residual_mem_neighbor (G : WGraph V) (B : EdgeBank V)
    (old : Partition V) {v u : V} (hu : u ∈ residualNeighbors G B old v) :
    u ∈ G.nbrs v :=
  (mem_filter.mp hu).1

/-- The two quantitative post-peeling estimates for a minority. Threshold and
band comparisons are rational; no exceptional case is needed when a residual
record is absent. -/
theorem minority_residual_geometry (G : WGraph V) (B : EdgeBank V)
    (old : Partition V) (X : Finset V) (hX : Respects old X) (v : V) (hv : v ∈ X)
    {r : ℚ} (hr : 0 < r) (hsmall : 64 * (X.card : ℚ) < r)
    (hmin : ∀ u ∈ G.nbrs v, 1 ≤ G.w v u)
    (hband : ∀ u ∈ residualNeighbors G B old v, r * G.w v u ≤ G.deg v)
    (hpeel : (residualNeighbors G B old v).Nonempty →
      3 * (knownNeighbors G B v).card < 2 * G.deg v) :
    ((residualNeighbors G B old v).Nonempty →
      (G.deg v : ℚ) / 4 ≤ residualDegree G B old v) ∧
      residualWeightTo G B old v X ≤ residualDegree G B old v / 16 := by
  classical
  by_cases ha : (residualNeighbors G B old v).Nonempty
  · have hpeat := hpeel ha
    obtain ⟨u, hu⟩ := ha
    have hrdeg : r ≤ G.deg v := by
      have hh := mul_le_mul_of_nonneg_left (hmin u (residual_mem_neighbor G B old hu)) hr.le
      exact (by simpa using hh.trans (hband u hu))
    have hcnt : (G.deg v : ℚ) ≤ (knownNeighbors G B v).card +
        (residualNeighbors G B old v).card + X.card := by
      have h := degree_le_known_add_residual_add_small G B old X hX v hv
      exact_mod_cast (h.trans (Nat.add_le_add_left (Nat.sub_le _ _) _))
    have hk : (3 : ℚ) * (knownNeighbors G B v).card < 2 * (G.deg v : ℚ) := by
      exact_mod_cast hpeat
    have hc : ((residualNeighbors G B old v).card : ℚ) ≤ residualDegree G B old v := by
      unfold residualDegree
      have h := sum_le_sum (s := residualNeighbors G B old v) (f := fun _ => (1 : ℚ))
        (g := G.w v) fun a ha => hmin a (residual_mem_neighbor G B old ha)
      simpa using h
    have hD : (G.deg v : ℚ) / 4 ≤ residualDegree G B old v := by linarith
    refine ⟨fun _ => hD, ?_⟩
    have hnon : 0 ≤ (G.deg v : ℚ) / r := by positivity
    calc
      residualWeightTo G B old v X ≤
          ∑ u ∈ (residualNeighbors G B old v) ∩ X, (G.deg v : ℚ) / r := by
        apply sum_le_sum
        intro a haa
        exact (le_div_iff₀ hr).mpr (by simpa [mul_comm] using hband a (mem_inter.mp haa).1)
      _ = (((residualNeighbors G B old v) ∩ X).card : ℚ) * ((G.deg v : ℚ) / r) := by
        simp [nsmul_eq_mul]
      _ ≤ (X.card : ℚ) * ((G.deg v : ℚ) / r) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card inter_subset_right) hnon
      _ ≤ (G.deg v : ℚ) / 64 := by
        have hx : (X.card : ℚ) ≤ r / 64 := by linarith
        refine (mul_le_mul_of_nonneg_right hx hnon).trans_eq ?_
        field_simp [hr.ne']
      _ ≤ residualDegree G B old v / 16 := by linarith
  · have hn := not_nonempty_iff_eq_empty.mp ha
    simp [hn, residualWeightTo, residualDegree]


theorem residualDegree_nonneg (G : WGraph V) (B : EdgeBank V) (old : Partition V) (v : V) :
    0 ≤ residualDegree G B old v :=
  sum_nonneg fun u _ => G.nonneg v u

/-- Summing the post-peel geometric bound gives the allowed weight of edges
whose other end is inside the minority. Internal incidences are counted twice. -/
theorem minority_residual_internal_le (G : WGraph V) (B : EdgeBank V)
    (old : Partition V) (X Y : Finset V) (hX : Respects old X) (hY : Y ⊆ X)
    {r : ℚ} (hr : 0 < r) (hsmall : 64 * (X.card : ℚ) < r)
    (hmin : ∀ v, ∀ u ∈ G.nbrs v, 1 ≤ G.w v u)
    (hband : ∀ v, ∀ u ∈ residualNeighbors G B old v, r * G.w v u ≤ G.deg v)
    (hpeel : ∀ v, (residualNeighbors G B old v).Nonempty →
      3 * (knownNeighbors G B v).card < 2 * G.deg v) :
    (∑ v ∈ Y, residualWeightTo G B old v X) ≤ (∑ v ∈ Y, residualDegree G B old v) / 16 := by
  simp only [div_eq_mul_inv, sum_mul]
  exact sum_le_sum fun v hv =>
    (minority_residual_geometry G B old X hX v (hY hv) hr hsmall
      (hmin v) (hband v) (hpeel v)).2

/-- Clipped layer coefficients give both diagonal bounds used by
`gain_le_three_eighths_of_passes`. A layer carrying positive volume at the moved
vertices is witnessed by a residual-active moved vertex with at least that
ordinary degree. -/
theorem minority_diagonal_bounds {I : Type} (G : WGraph V) (B : EdgeBank V)
    (old : Partition V) (X Y : Finset V) (hX : Respects old X) (hY : Y ⊆ X)
    {r : ℚ} (hr : 0 < r) (hsmall : 64 * (X.card : ℚ) < r)
    (hmin : ∀ v, ∀ u ∈ G.nbrs v, 1 ≤ G.w v u)
    (hband : ∀ v, ∀ u ∈ residualNeighbors G B old v, r * G.w v u ≤ G.deg v)
    (hpeel : ∀ v, (residualNeighbors G B old v).Nonempty →
      3 * (knownNeighbors G B v).card < 2 * G.deg v)
    (layers : Finset I) (D h : I → ℚ) {K : ℚ}
    (hD : ∀ i ∈ layers, 0 ≤ D i) (hK : ∀ i ∈ layers, h i ≤ K)
    (hactive : ∀ i ∈ layers, 0 < D i → ∃ v ∈ Y,
      (residualNeighbors G B old v).Nonempty ∧ h i ≤ G.deg v)
    (hsum : (∑ i ∈ layers, D i) = ∑ v ∈ Y, residualDegree G B old v) :
    let total := ∑ i ∈ layers, D i
    (∑ i ∈ layers, h i * D i) ≤ 4 * total ^ 2 ∧
      (∑ i ∈ layers, h i * D i) ≤ K * total := by
  dsimp only
  constructor
  · let total := ∑ i ∈ layers, D i
    calc
      _ ≤ ∑ i ∈ layers, (4 * total) * D i := by
        apply sum_le_sum
        intro i hi
        rcases (hD i hi).eq_or_lt with hz | hpos
        · rw [← hz, mul_zero, mul_zero]
        · obtain ⟨v, hv, ha, hdeg⟩ := hactive i hi hpos
          have hD := (minority_residual_geometry G B old X hX v (hY hv) hr hsmall
            (hmin v) (hband v) (hpeel v)).1 ha
          have htot : residualDegree G B old v ≤ total := by
            rw [show total = _ from hsum]
            exact single_le_sum (fun u _ => residualDegree_nonneg G B old u) hv
          exact mul_le_mul_of_nonneg_right (by linarith) hpos.le
      _ = _ := by rw [← mul_sum]; change 4 * total * total = 4 * total ^ 2; ring
  · rw [mul_sum]
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hK i hi) (hD i hi)

end QuantumQueryProblems.MinimumSTCut.Upper
