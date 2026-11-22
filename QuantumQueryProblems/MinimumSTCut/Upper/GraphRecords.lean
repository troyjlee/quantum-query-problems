import QuantumQueryProblems.MinimumSTCut.Upper.MoveGeometry
import QuantumQueryProblems.MinimumSTCut.Upper.PostPeel

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

/-!
# Connecting unordered graph edges to incidence records
-/

namespace QuantumQueryProblems.MinimumSTCut.Upper

open Finset MinimumCut

variable {V : Type} [Fintype V] [DecidableEq V]

private theorem recordEnds_exists (e : Sym2 V) : ∃ p : V × V, s(p.1, p.2) = e := by
  induction e using Sym2.ind with
  | h u v => exact ⟨(u, v), rfl⟩

/-- A fixed orientation for a proof that reads unordered graph edges as records.
The orientation can be changed freely in all symmetric record sums. -/
noncomputable def recordEnds (e : Sym2 V) : V × V := Classical.choose (recordEnds_exists e)

theorem recordEnds_eq (e : Sym2 V) : s((recordEnds e).1, (recordEnds e).2) = e :=
  Classical.choose_spec (recordEnds_exists e)

theorem cutEdges_iff_recordEnds (G : WGraph V) (S : Finset V) (e : Sym2 V) :
    e ∈ cutEdges G S ↔ e ∈ G.edges ∧
      ¬ ((recordEnds e).1 ∈ S ↔ (recordEnds e).2 ∈ S) := by
  unfold cutEdges
  constructor
  · intro he
    obtain ⟨heG, x, hx, y, hy, hxy⟩ := mem_filter.mp he
    have h := (recordEnds_eq e).trans hxy
    rw [Sym2.eq_iff] at h
    rcases h with ⟨hx', hy'⟩ | ⟨hx', hy'⟩
    · rw [hx', hy']
      exact ⟨heG, fun hh => (mem_compl.mp hy) (hh.mp hx)⟩
    · rw [hx', hy']
      exact ⟨heG, fun hh => (mem_compl.mp hy) (hh.mpr hx)⟩
  · rintro ⟨he, hsep⟩
    by_cases h₁ : (recordEnds e).1 ∈ S
    · have h₂ : (recordEnds e).2 ∉ S := fun h => hsep (iff_of_true h₁ h)
      exact mem_filter.mpr ⟨he, _, h₁, _, mem_compl.mpr h₂, (recordEnds_eq e).symm⟩
    · have h₂ : (recordEnds e).2 ∈ S := by
        by_contra hn
        exact hsep (iff_of_false h₁ hn)
      have hr := (recordEnds_eq e).symm.trans Sym2.eq_swap
      exact mem_filter.mpr ⟨he, _, h₂, _, mem_compl.mpr h₁, hr⟩

theorem shoreRecordWeight_eq_cutWeight (G : WGraph V) (S : Finset V) :
    shoreRecordWeight G.edges G.wPair (fun e => (recordEnds e).1) (fun e => (recordEnds e).2) S =
      cutWeight G S := by
  unfold shoreRecordWeight
  rw [cutWeight_eq_sum_cutEdges G S]
  have hEq : G.edges.filter (fun e => ¬ ((recordEnds e).1 ∈ S ↔ (recordEnds e).2 ∈ S)) =
      cutEdges G S := by
    ext e
    rw [mem_filter, cutEdges_iff_recordEnds]
  rw [← hEq, sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases h : (recordEnds i).1 ∈ S ↔ (recordEnds i).2 ∈ S <;> simp [h]

/-- An unbanked, nonresidual edge lies inside one old atom and is inert under
any legal group move. This discharges the record lower bound's inertness
hypothesis for the graph row state. -/
theorem inert_of_unbanked_nonresidual (G : WGraph V) (B : EdgeBank V)
    (old : Partition V) (Y : Finset V) (hY : Respects old Y)
    {x y : V} (hxy : 0 < G.w x y) (hb : B.record s(x, y) = none)
    (hr : y ∉ residualNeighbors G B old x) : x ∈ Y ↔ y ∈ Y := by
  have he : old.part y = old.part x := by
    by_contra hn
    apply hr
    unfold residualNeighbors
    apply mem_filter.mpr
    refine ⟨mem_filter.mpr ⟨mem_univ y, hxy⟩, ?_, hn⟩
    rwa [Sym2.eq_swap]
  apply (respects_iff_pairwise old Y).mp hY
    (old.part x) (old.part_mem.mpr (mem_univ _)) x (old.mem_part (mem_univ _)) y
  exact he ▸ old.mem_part (mem_univ _)

end QuantumQueryProblems.MinimumSTCut.Upper
