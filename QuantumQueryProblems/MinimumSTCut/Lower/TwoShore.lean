import QuantumQueryProblems.MinimumSTCut.Basic

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-!
# A fixed threshold for the terminal-cut lower bound

Two explicit feasible shores compete, and all other feasible shores cost more than the
threshold shore. This file isolates the exact-value and unique-shore arguments from the
adjacency-array construction.
-/

namespace QuantumQueryProblems.MinimumSTCut.Lower

open MinimumCut (WGraph cutWeight)

variable {V : Type} [Fintype V] [DecidableEq V] {G : WGraph V} {s t : V}
variable {threshold variableShore : Finset V}

/-- An optimum is one of two competitor shores if all alternatives exceed the fixed threshold. -/
theorem isMinSTShore_eq_of_two
    (hthreshold : IsSTShore s t threshold)
    (hother : ∀ S, IsSTShore s t S → S ≠ threshold → S ≠ variableShore →
      cutWeight G threshold < cutWeight G S)
    {S : Finset V} (hS : IsMinSTShore G s t S) :
    S = threshold ∨ S = variableShore := by
  by_cases heq : S = threshold
  · exact Or.inl heq
  by_cases hv : S = variableShore
  · exact Or.inr hv
  exact False.elim ((not_lt_of_ge (hS.2 threshold hthreshold)) (hother S hS.1 heq hv))

theorem stMinCut_eq_min_of_two
    (hthreshold : IsSTShore s t threshold) (hvariable : IsSTShore s t variableShore)
    (hother : ∀ S, IsSTShore s t S → S ≠ threshold → S ≠ variableShore →
      cutWeight G threshold < cutWeight G S) :
    stMinCut G s t = min (cutWeight G threshold) (cutWeight G variableShore) := by
  have hst : s ≠ t := fun h => hthreshold.2 (h ▸ hthreshold.1)
  refine le_antisymm (le_min (stMinCut_le hthreshold) (stMinCut_le hvariable))
    (le_stMinCut hst ?_)
  intro S hS
  by_cases h₁ : S = threshold
  · rw [h₁]
    exact min_le_left _ _
  by_cases h₂ : S = variableShore
  · rw [h₂]
    exact min_le_right _ _
  exact (min_le_left _ _).trans (hother S hS h₁ h₂).le

/-- The lighter of the two competitor shores is the unique optimum below threshold. -/
theorem variableShore_of_lt_threshold
    (hthreshold : IsSTShore s t threshold) (hvariable : IsSTShore s t variableShore)
    (hother : ∀ S, IsSTShore s t S → S ≠ threshold → S ≠ variableShore →
      cutWeight G threshold < cutWeight G S)
    (hlt : cutWeight G variableShore < cutWeight G threshold)
    {S : Finset V} (hS : IsMinSTShore G s t S) : S = variableShore := by
  rcases isMinSTShore_eq_of_two hthreshold hother hS with rfl | hv
  · exact False.elim (not_lt_of_ge (hS.2 variableShore hvariable) hlt)
  · exact hv

/-- The threshold shore is the unique optimum above threshold. -/
theorem thresholdShore_of_threshold_lt
    (hthreshold : IsSTShore s t threshold)
    (hother : ∀ S, IsSTShore s t S → S ≠ threshold → S ≠ variableShore →
      cutWeight G threshold < cutWeight G S)
    (hlt : cutWeight G threshold < cutWeight G variableShore)
    {S : Finset V} (hS : IsMinSTShore G s t S) : S = threshold := by
  rcases isMinSTShore_eq_of_two hthreshold hother hS with heq | rfl
  · exact heq
  · exact False.elim (not_lt_of_ge (hS.2 threshold hthreshold) hlt)

end QuantumQueryProblems.MinimumSTCut.Lower
