import QuantumQueryProblems.GraphCollision.Upper.FiveEighths.SignedIsolation
import QuantumQueryProblems.GraphCollision.Reductions
import QuantumQueryComplexity.Quantum.IndexCopy

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Lifting the isolated test to general graphs

The reduction to a bipartite double cover is followed by row isolation. The
tests receive arbitrary marks on the two sides. Only after removing the
promise do we restrict the inputs to agree on the two copies of each label.
-/

namespace QuantumQueryProblems.GraphCollision.Upper.FiveEighths

open QuantumQueryComplexity Finset

variable {V : Type} [Fintype V] [DecidableEq V] {q : ℕ}

/-- The labels of one side of a bipartite double cover. -/
def copySide (V : Type) [Fintype V] [DecidableEq V] (b : Bool) : Finset (V × Bool) :=
  univ.image (fun i : V => (i, b))

@[simp] theorem mem_copySide (b : Bool) (v : V × Bool) :
    v ∈ copySide V b ↔ v.2 = b := by
  obtain ⟨i, c⟩ := v
  simp [copySide, eq_comm]

@[simp] theorem card_copySide (V : Type) [Fintype V] [DecidableEq V] (b : Bool) :
    (copySide V b).card = Fintype.card V := by
  rw [copySide, card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h), card_univ]

theorem sides_doubleCover (G : SimpleGraph V) :
    Sides (doubleCover G) (copySide V false) (copySide V true) := by
  constructor
  · rw [disjoint_left]
    intro i hi hi'
    exact Bool.false_ne_true (((mem_copySide false i).mp hi).symm.trans
      ((mem_copySide true i).mp hi'))
  · rintro ⟨i, b⟩ ⟨j, c⟩ h
    have he : b ≠ c := h.1
    cases b <;> cases c <;> simp_all

/-- The only algorithms needed for a general graph are promised bipartite
subgraph tests on two equally sized sides. -/
theorem exists_doubleCoverTest (G : SimpleGraph V)
    (tests : ∀ H : SimpleGraph (V × Bool), H ≤ doubleCover G →
      ThinTest H (copySide V false) (copySide V true) q) :
    ∃ P : (V → Bool) → Bool → ℝ,
      Realizes (id : (V → Bool) → V → Bool)
        (isolationBudget (2 * Fintype.card V) q) P ∧
      IsPromiseLaw P (HasCollision G) (fun x => ¬ HasCollision G x) (1 / 16) := by
  classical
  obtain ⟨P, hP, hy, hn⟩ := (sides_doubleCover G).exists_isolatedTest tests
  rw [card_doubleCover_vertices] at hP
  exact ⟨_, hP.reindex Prod.fst, fun x h => hy _ ((hasCollision_doubleCover_iff x).mpr h),
    fun x h => hn _ (fun h' => h ((hasCollision_doubleCover_iff x).mp h'))⟩

/-- The resulting fixed-budget algorithm for unrestricted graph collision. -/
theorem exists_alg_of_thinTests (G : SimpleGraph V) [DecidableRel G.Adj]
    (tests : ∀ H : SimpleGraph (V × Bool), H ≤ doubleCover G →
      ThinTest H (copySide V false) (copySide V true) q) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (alg : QAlg V Bool Bool W),
      ComputesWithErrorOn alg (isolationBudget (2 * Fintype.card V) q)
        id (graphCollision G) (1 / 16) := by
  obtain ⟨P, ⟨W, fW, dW, alg, h⟩, hy, hn⟩ := exists_doubleCoverTest G tests
  refine ⟨W, fW, dW, alg, fun x => ?_⟩
  rw [h x]
  by_cases hc : HasCollision G x
  · rw [(graphCollision_eq_true_iff x).mpr hc]
    exact hy x hc
  · rw [Bool.eq_false_iff.mpr (mt (graphCollision_eq_true_iff x).mp hc)]
    exact hn x hc

/-- Query complexity on an arbitrary finite graph from the tests on its double cover. -/
theorem boundedErrorQQuery_le_of_thinTests (G : SimpleGraph V) [DecidableRel G.Adj]
    (tests : ∀ H : SimpleGraph (V × Bool), H ≤ doubleCover G →
      ThinTest H (copySide V false) (copySide V true) q) :
    boundedErrorQQuery (graphCollision G) ≤ isolationBudget (2 * Fintype.card V) q := by
  obtain ⟨W, _, _, alg, h⟩ := exists_alg_of_thinTests G tests
  exact qQueryOn_le (h.mono (by norm_num : (1 : ℝ) / 16 ≤ 1 / 3))

/-- The cost of the lifted test is linear in the call budget up to a square root
of a logarithm in the original number of vertices. -/
theorem boundedErrorQQuery_le_real_of_thinTests (G : SimpleGraph V) [DecidableRel G.Adj]
    (tests : ∀ H : SimpleGraph (V × Bool), H ≤ doubleCover G →
      ThinTest H (copySide V false) (copySide V true) q) :
    (boundedErrorQQuery (graphCollision G) : ℝ) ≤
      10 ^ 6 * ((q : ℝ) + 1) * Real.sqrt (Isolation.guesses (2 * Fintype.card V)) :=
  (Nat.cast_le.mpr (boundedErrorQQuery_le_of_thinTests G tests)).trans
    (isolationBudget_le _ _)

end QuantumQueryProblems.GraphCollision.Upper.FiveEighths
