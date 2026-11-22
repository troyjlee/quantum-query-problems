import QuantumQueryProblems.MinimumCut.Basic

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Exact minimum cut with prescribed terminals

Shore outputs are oriented: they contain the source but not the sink. The existing weighted graph
and cut weight definitions are shared with global minimum cut.
-/

namespace QuantumQueryProblems.MinimumSTCut

open Finset
open MinimumCut (WGraph cutWeight)

variable {V : Type} [Fintype V] [DecidableEq V]

/-- A feasible shore contains the source and excludes the sink. -/
def IsSTShore (s t : V) (S : Finset V) : Prop := s ∈ S ∧ t ∉ S

instance (s t : V) : DecidablePred (IsSTShore s t) := fun S => by
  unfold IsSTShore
  infer_instance

/-- The finite family of feasible shores. -/
def shores (s t : V) : Finset (Finset V) := univ.filter (IsSTShore s t)

@[simp] theorem mem_shores {s t : V} {S : Finset V} :
    S ∈ shores s t ↔ IsSTShore s t S := by simp [shores]

theorem isSTShore_singleton {s t : V} (hst : s ≠ t) : IsSTShore s t {s} := by
  simp [IsSTShore, Ne.symm hst]

theorem shores_nonempty {s t : V} (hst : s ≠ t) : (shores s t).Nonempty :=
  ⟨{s}, mem_shores.mpr (isSTShore_singleton hst)⟩

/-- Exact minimum value, set to zero on the degenerate coincident-terminal input. -/
def stMinCut (G : WGraph V) (s t : V) : ℚ :=
  if h : (shores s t).Nonempty then (shores s t).inf' h (cutWeight G) else 0

/-- A legal shore attaining the minimum. -/
def IsMinSTShore (G : WGraph V) (s t : V) (S : Finset V) : Prop :=
  IsSTShore s t S ∧ ∀ T, IsSTShore s t T → cutWeight G S ≤ cutWeight G T

instance (G : WGraph V) (s t : V) : DecidablePred (IsMinSTShore G s t) := fun S => by
  unfold IsMinSTShore
  infer_instance

theorem stMinCut_le {G : WGraph V} {s t : V} {S : Finset V} (hS : IsSTShore s t S) :
    stMinCut G s t ≤ cutWeight G S := by
  have hmem := mem_shores.mpr hS
  rw [stMinCut, dite_eq_left (show (shores s t).Nonempty from ⟨S, hmem⟩)]
  exact inf'_le (cutWeight G) hmem

theorem le_stMinCut {G : WGraph V} {s t : V} (hst : s ≠ t) {b : ℚ}
    (hb : ∀ S, IsSTShore s t S → b ≤ cutWeight G S) : b ≤ stMinCut G s t := by
  rw [stMinCut, dite_eq_left (shores_nonempty hst)]
  exact le_inf' _ _ fun S hS => hb S (mem_shores.mp hS)

theorem isMinSTShore_iff {G : WGraph V} {s t : V} {S : Finset V} :
    IsMinSTShore G s t S ↔ IsSTShore s t S ∧ cutWeight G S = stMinCut G s t := by
  constructor
  · rintro ⟨hS, hmin⟩
    have hst : s ≠ t := fun h => hS.2 (h ▸ hS.1)
    exact ⟨hS, le_antisymm (le_stMinCut hst hmin) (stMinCut_le hS)⟩
  · rintro ⟨hS, heq⟩
    exact ⟨hS, fun T hT => heq ▸ stMinCut_le hT⟩

theorem exists_isMinSTShore (G : WGraph V) {s t : V} (hst : s ≠ t) :
    ∃ S, IsMinSTShore G s t S := by
  have hn := shores_nonempty hst
  obtain ⟨S, hS, hmin⟩ :=
    Finset.exists_mem_eq_inf' hn (cutWeight G)
  exact ⟨S, isMinSTShore_iff.mpr ⟨mem_shores.mp hS, by
    rw [stMinCut, dite_eq_left hn]
    exact hmin.symm⟩⟩

/-- The exact-value output can be represented by any finite public code with a decoder. -/
def IsValueOutput {C : Type} (decode : C → ℚ) (G : WGraph V) (s t : V) (o : C) : Prop :=
  decode o = stMinCut G s t

instance {C : Type} (decode : C → ℚ) (G : WGraph V) (s t : V) :
    DecidablePred (IsValueOutput decode G s t) := fun o => by
  unfold IsValueOutput
  infer_instance

end QuantumQueryProblems.MinimumSTCut
