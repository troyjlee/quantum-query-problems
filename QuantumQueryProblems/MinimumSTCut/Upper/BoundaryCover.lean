import QuantumQueryProblems.MinimumSTCut.Upper.Acquisition

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

/-!
# Weighted cover of the crossing records

Records carry endpoints and a nonnegative weight. The coarse boundary and the
minority incidence volumes are both defined on those records, so the proof does
not count a parallel or repeated record only once.
-/

namespace QuantumQueryProblems.MinimumSTCut.Upper

open Finset

variable {V E : Type} [Fintype V] [DecidableEq V]

/-- A canonical smallest side of a retained shore inside a coarse part. -/
def minority (P S : Finset V) : Finset V :=
  if (P ∩ S).card ≤ (P \ S).card then P ∩ S else P \ S

theorem minority_subset (P S : Finset V) : minority P S ⊆ P := by
  unfold minority
  split_ifs
  · exact inter_subset_left
  · exact sdiff_subset

/-- When no retained shore splits a part into two large pieces, each chosen
minority is strictly smaller than the split threshold. -/
theorem minority_card_lt {P S : Finset V} {t : ℕ}
    (hstop : ¬ (t ≤ (P ∩ S).card ∧ t ≤ (P \ S).card)) :
    (minority P S).card < t := by
  unfold minority
  split_ifs with hs <;> omega

/-- Any two vertices separated by a retained shore have an endpoint on its
minority side inside their common coarse part. -/
theorem touches_minority_of_separated {P S : Finset V} {x y : V}
    (hx : x ∈ P) (hy : y ∈ P) (hsep : ¬ (x ∈ S ↔ y ∈ S)) :
    x ∈ minority P S ∨ y ∈ minority P S := by
  unfold minority
  split_ifs <;> by_cases hxs : x ∈ S <;> by_cases hys : y ∈ S <;> simp_all

/-- Union of all the minorities in one coarse part. -/
def minorityUnion (retained : Finset (Finset V)) (P : Finset V) : Finset V :=
  retained.biUnion (minority P)

theorem minorityUnion_subset (retained : Finset (Finset V)) (P : Finset V) :
    minorityUnion retained P ⊆ P := by
  intro u hu
  obtain ⟨S, _, h⟩ := mem_biUnion.mp hu
  exact minority_subset P S h

private theorem touches_union_of_separated {retained : Finset (Finset V)} {P S : Finset V}
    {x y : V} (hS : S ∈ retained) (hx : x ∈ P) (hy : y ∈ P)
    (hsep : ¬ (x ∈ S ↔ y ∈ S)) :
    x ∈ minorityUnion retained P ∨ y ∈ minorityUnion retained P := by
  rcases touches_minority_of_separated hx hy hsep with h | h
  · exact Or.inl (mem_biUnion.mpr ⟨S, hS, h⟩)
  · exact Or.inr (mem_biUnion.mpr ⟨S, hS, h⟩)

/-- Charge an incidence whenever its endpoint is in the minority union. -/
def incidenceCharge (U : Finset V) (x y : V) : ℚ :=
  (if x ∈ U then 1 else 0) + (if y ∈ U then 1 else 0)

/-- Charge an incidence only if its other endpoint is outside the coarse part. -/
def outgoingCharge (P U : Finset V) (x y : V) : ℚ :=
  (if x ∈ U ∧ y ∉ P then 1 else 0) + (if y ∈ U ∧ x ∉ P then 1 else 0)

private theorem incidenceCharge_nonneg (U : Finset V) (x y : V) :
    0 ≤ incidenceCharge U x y := by
  unfold incidenceCharge
  split_ifs <;> norm_num

private theorem one_le_incidenceCharge {U : Finset V} {x y : V}
    (hc : x ∈ U ∨ y ∈ U) : 1 ≤ incidenceCharge U x y := by
  unfold incidenceCharge
  split_ifs <;> simp_all

private theorem one_outgoing_sum_le (P : Partition V) (U : Finset V → Finset V)
    (hU : ∀ B ∈ P.parts, U B ⊆ B) (x y : V) :
    (∑ B ∈ P.parts, if x ∈ U B ∧ y ∉ B then (1 : ℚ) else 0) ≤
      (if P.part x = P.part y then 0 else 1) := by
  have hxpart : P.part x ∈ P.parts := P.part_mem.mpr (mem_univ x)
  have hypart : P.part y ∈ P.parts := P.part_mem.mpr (mem_univ y)
  by_cases hsame : P.part x = P.part y
  · rw [ite_eq_left hsame]
    have hz : ∀ B ∈ P.parts, ¬ (x ∈ U B ∧ y ∉ B) := by
      intro B hB hc
      have he := P.part_eq_of_mem hB (hU B hB hc.1)
      exact hc.2 ((P.part_eq_iff_mem hB).mp (hsame.symm.trans he))
    exact le_of_eq (sum_eq_zero fun B hB => by simp [hz B hB])
  · rw [ite_eq_right hsame]
    calc
      _ ≤ ∑ B ∈ P.parts, if B = P.part x then (1 : ℚ) else 0 := by
        apply sum_le_sum
        intro B hB
        split_ifs with hh hx hx
        · norm_num
        · exact False.elim (hx (P.part_eq_of_mem hB (hU B hB hh.1)).symm)
        · norm_num
        · norm_num
      _ = 1 := by simp [hxpart]

theorem outgoing_sum_le_two (P : Partition V) (U : Finset V → Finset V)
    (hU : ∀ B ∈ P.parts, U B ⊆ B) (x y : V) :
    (∑ B ∈ P.parts, outgoingCharge B (U B) x y) ≤
      (if P.part x = P.part y then 0 else 2) := by
  have h₁ := one_outgoing_sum_le P U hU x y
  have h₂ := one_outgoing_sum_le P U hU y x
  unfold outgoingCharge
  rw [sum_add_distrib]
  by_cases he : P.part x = P.part y
  · simp only [he, ite_true] at h₁ h₂ ⊢
    linarith
  · have he' := Ne.symm he
    simp only [he, he', ite_false] at h₁ h₂ ⊢
    linarith

variable [DecidableEq E]

/-- Weight of all records crossing the coarse partition. -/
noncomputable def coarseRecordWeight (all : Finset E) (w : E → ℚ) (u v : E → V)
    (P : Partition V) : ℚ := by
  classical
  exact ∑ e ∈ all, if P.part (u e) = P.part (v e) then 0 else w e

/-- Sum of all minority-to-exterior charges is at most twice the coarse weight. -/
theorem outgoing_weight_le_two_coarse (all : Finset E) (w : E → ℚ) (u v : E → V)
    (hw : ∀ e ∈ all, 0 ≤ w e) (P : Partition V) (U : Finset V → Finset V)
    (hU : ∀ B ∈ P.parts, U B ⊆ B) :
    (∑ B ∈ P.parts, ∑ e ∈ all, w e * outgoingCharge B (U B) (u e) (v e)) ≤
      2 * coarseRecordWeight all w u v P := by
  classical
  unfold coarseRecordWeight
  rw [sum_comm, mul_sum]
  apply sum_le_sum
  intro e he
  rw [← mul_sum]
  have h := mul_le_mul_of_nonneg_left (outgoing_sum_le_two P U hU (u e) (v e)) (hw e he)
  by_cases hs : P.part (u e) = P.part (v e) <;> simpa [hs, mul_comm] using h

/-- Every next-boundary edge belongs either to the coarse boundary or to some
minority incidence volume. To apply this lemma to the sweep, supply the cut
witness for endpoints that lie in the same coarse part. -/
theorem boundary_weight_le_coarse_add_incidence
    (all residual boundary : Finset E) (w : E → ℚ) (u v : E → V)
    (hbr : boundary ⊆ residual) (hra : residual ⊆ all) (hw : ∀ e ∈ all, 0 ≤ w e)
    (P : Partition V) (retained : Finset (Finset V))
    (hWitness : ∀ e ∈ boundary, P.part (u e) = P.part (v e) →
      ∃ S ∈ retained, ¬ (u e ∈ S ↔ v e ∈ S)) :
    (∑ e ∈ boundary, w e) ≤ coarseRecordWeight all w u v P +
      ∑ B ∈ P.parts, ∑ e ∈ residual,
        w e * incidenceCharge (minorityUnion retained B) (u e) (v e) := by
  classical
  let cross := fun e => if P.part (u e) = P.part (v e) then 0 else w e
  let charge := fun e B => w e * incidenceCharge (minorityUnion retained B) (u e) (v e)
  have charge_nonneg : ∀ e ∈ all, ∀ B : Finset V, 0 ≤ charge e B :=
    fun e he B => mul_nonneg (hw e he) (incidenceCharge_nonneg _ _ _)
  have hpt e (he : e ∈ boundary) : w e ≤ cross e + ∑ B ∈ P.parts, charge e B := by
    by_cases heq : P.part (u e) = P.part (v e)
    · obtain ⟨S, hS, hs⟩ := hWitness e he heq
      have hu : u e ∈ P.part (u e) := P.mem_part (mem_univ _)
      have hv : v e ∈ P.part (u e) := heq.symm ▸ P.mem_part (mem_univ _)
      have hb : P.part (u e) ∈ P.parts := P.part_mem.mpr (mem_univ _)
      have hTouch := touches_union_of_separated hS hu hv hs
      have hone := one_le_incidenceCharge hTouch
      have hc : w e ≤ charge e (P.part (u e)) := by
        simpa [charge] using mul_le_mul_of_nonneg_left hone (hw e (hra (hbr he)))
      exact (by simpa [cross, heq] using hc.trans (single_le_sum
        (fun B _ => charge_nonneg e (hra (hbr he)) B) hb))
    · have hn : 0 ≤ ∑ B ∈ P.parts, charge e B :=
        sum_nonneg fun B _ => charge_nonneg e (hra (hbr he)) B
      simpa [cross, heq] using (le_add_of_nonneg_right hn : w e ≤ w e + _)
  have hSum : (∑ e ∈ boundary, w e) ≤
      (∑ e ∈ boundary, cross e) + ∑ B ∈ P.parts, ∑ e ∈ boundary, charge e B := by
    have h := sum_le_sum hpt
    rw [sum_add_distrib, sum_comm (s := boundary)] at h
    exact h
  refine hSum.trans (add_le_add ?_ ?_)
  · unfold coarseRecordWeight
    exact sum_le_sum_of_subset_of_nonneg (hbr.trans hra) fun e he _ => by
      dsimp [cross]
      split_ifs
      · exact le_rfl
      · exact hw e he
  · apply sum_le_sum
    intro B _
    exact sum_le_sum_of_subset_of_nonneg hbr fun e he _ => charge_nonneg e (hra he) B

private theorem same_atom_of_agree {cuts : Finset (Finset V)} {u v : V}
    (h : ∀ S ∈ cuts, (u ∈ S ↔ v ∈ S)) :
    (MinimumCut.atoms cuts).part u = (MinimumCut.atoms cuts).part v := by
  let P := MinimumCut.atoms cuts
  have hP : P.part u ∈ P.parts := P.part_mem.mpr (mem_univ _)
  have hu := P.mem_part (a := u) (mem_univ _)
  apply (P.part_eq_of_mem hP ?_).symm
  change P.part u ∈ (Finpartition.atomise univ cuts).parts at hP
  rw [Finpartition.mem_atomise] at hP
  obtain ⟨-, signature, _, hEq⟩ := hP
  rw [← hEq] at hu ⊢
  simp only [mem_filter, mem_univ, true_and] at hu ⊢
  intro S hS
  exact (hu S hS).trans (h S hS)

/-- The next atoms retain all distinguishing signatures and keep the terminals as singletons. -/
noncomputable def nextAtoms (retained : Finset (Finset V)) (s t : V) : Partition V :=
  MinimumCut.atoms (insert {s} (insert {t} retained))

theorem nextAtoms_witness {retained : Finset (Finset V)} {s t u v : V}
    (P : Partition V) (hs : MinimumCut.Respects P {s}) (ht : MinimumCut.Respects P {t})
    (hP : P.part u = P.part v)
    (hNext : (nextAtoms retained s t).part u ≠ (nextAtoms retained s t).part v) :
    ∃ S ∈ retained, ¬ (u ∈ S ↔ v ∈ S) := by
  classical
  by_contra! h
  apply hNext
  apply same_atom_of_agree
  intro S hS
  have hpart : P.part u ∈ P.parts := P.part_mem.mpr (mem_univ _)
  have hu : u ∈ P.part u := P.mem_part (mem_univ _)
  have hv : v ∈ P.part u := hP.symm ▸ P.mem_part (mem_univ _)
  simp only [mem_insert] at hS
  rcases hS with rfl | rfl | hS
  · exact (respects_iff_pairwise P _).mp hs _ hpart _ hu _ hv
  · exact (respects_iff_pairwise P _).mp ht _ hpart _ hu _ hv
  · exact h S hS

theorem nextAtoms_coarsens {retained : Finset (Finset V)} {s t : V}
    (P : Partition V) (hs : MinimumCut.Respects P {s}) (ht : MinimumCut.Respects P {t})
    (hlegal : ∀ S ∈ retained, MinimumCut.Respects P S) :
    Coarsens (nextAtoms retained s t) P := by
  classical
  intro A hA
  obtain ⟨u, hu⟩ := P.nonempty_of_mem_parts hA
  let Q := nextAtoms retained s t
  refine ⟨Q.part u, Q.part_mem.mpr (mem_univ _), fun v hv => ?_⟩
  have h : Q.part v = Q.part u := by
    apply same_atom_of_agree
    intro S hS
    have hh : MinimumCut.Respects P S := by
      simp only [mem_insert] at hS
      rcases hS with rfl | rfl | hS
      · exact hs
      · exact ht
      · exact hlegal S hS
    exact (respects_iff_pairwise P _).mp hh _ hA _ hv _ hu
  exact (Q.mem_part_iff_part_eq_part (mem_univ v) (mem_univ u)).mpr h

/-- Concrete mark count from the partition argument, the minority-volume
certificate on each coarse part, and the positive minimum weight of marked edges. -/
theorem round_marks_le_cap
    (all residual marks : Finset E) (w : E → ℚ) (u v : E → V)
    (hra : residual ⊆ all) (hw : ∀ e ∈ all, 0 ≤ w e)
    (P : Partition V) (retained : Finset (Finset V)) (s t : V)
    (hs : MinimumCut.Respects P {s}) (ht : MinimumCut.Respects P {t})
    {N : ℕ} {r K h : ℚ} (hr : 0 < r) (hh : 0 < h)
    (hcoarse : coarseRecordWeight all w u v P ≤ 130 * Fintype.card V * K / r)
    (hvolume : ∀ B ∈ P.parts,
      (∑ e ∈ residual, w e * incidenceCharge (minorityUnion retained B) (u e) (v e)) ≤
        4 * ∑ e ∈ all, w e * outgoingCharge B (minorityUnion retained B) (u e) (v e))
    (hmarked : ∀ e ∈ marks, e ∈ residual ∧
      (nextAtoms retained s t).part (u e) ≠ (nextAtoms retained s t).part (v e))
    (hslot : marks.card ≤ N)
    (hweight : ∀ e ∈ marks, h / (2 * r) ≤ w e) :
    marks.card ≤ min N ⌊2340 * Fintype.card V * K / h⌋₊ := by
  classical
  let boundary := residual.filter fun e =>
    (nextAtoms retained s t).part (u e) ≠ (nextAtoms retained s t).part (v e)
  have hb : boundary ⊆ residual := filter_subset _ _
  have hm : marks ⊆ boundary := fun e he => mem_filter.mpr (hmarked e he)
  have hwit e (he : e ∈ boundary) (heq : P.part (u e) = P.part (v e)) :=
    nextAtoms_witness P hs ht heq (mem_filter.mp he).2
  have hcover := boundary_weight_le_coarse_add_incidence all residual boundary w u v hb hra hw
    P retained hwit
  have hout := outgoing_weight_le_two_coarse all w u v hw P (minorityUnion retained)
    (fun B _ => minorityUnion_subset retained B)
  have hsum := sum_le_sum hvolume
  rw [← mul_sum] at hsum
  exact mark_card_le_cap marks boundary w hr hh (fun e he => hw e (hra (hb he)))
    hm hslot hweight (residual_weight_cap hcoarse hout hsum hcover)

end QuantumQueryProblems.MinimumSTCut.Upper
