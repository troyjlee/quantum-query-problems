import QuantumQueryProblems.GraphCollision.Upper.FiveEighths.Split
import QuantumQueryProblems.GraphCollision.Upper.FiveEighths.SignedGraph

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# A hereditary promise on positive inputs
-/

namespace QuantumQueryProblems.GraphCollision.Upper.FiveEighths

open Finset


variable {V : Type} [Fintype V] [DecidableEq V]

/-- Each marked column has at most one marked neighbor in the row set. -/
def Thin (G : SimpleGraph V) (A B : Finset V) (x : V → Bool) : Prop :=
  ∀ u ∈ B, x u = true → ∀ v ∈ A, G.Adj u v → x v = true →
    ∀ w ∈ A, G.Adj u w → x w = true → w = v

variable {G H : SimpleGraph V} {A B A' B' : Finset V} {x : V → Bool}

theorem Thin.mono (h : Thin G A B x) (le : H ≤ G) (ha : A' ⊆ A) (hb : B' ⊆ B) :
    Thin H A' B' x :=
  fun u hu hxu v hv e hxv w hw f hxw => h u (hb hu) hxu v (ha hv) (le e) hxv w (ha hw) (le f) hxw

theorem Sides.collision (s : Sides G A B) (hc : HasCollision G x) :
    ∃ u ∈ B, ∃ v ∈ A, G.Adj u v ∧ x u = true ∧ x v = true := by
  obtain ⟨u,v,e,hu,hv⟩ := hc
  rcases s.bip u v e with h | h
  · exact ⟨v,h.2,u,h.1,e.symm,hv,hu⟩
  · exact ⟨u,h.1,v,h.2,e,hu,hv⟩

theorem Thin.positive (h : Thin G A B x) (s : Sides G A B) (hc : HasCollision G x) :
    signedPositive G A B x := by
  obtain ⟨u,hu,v,hv,e,hxu,hxv⟩ := s.collision hc
  exact ⟨u,hu,v,hv,e,hxu,hxv,h u hu hxu v hv e hxv⟩

end QuantumQueryProblems.GraphCollision.Upper.FiveEighths
