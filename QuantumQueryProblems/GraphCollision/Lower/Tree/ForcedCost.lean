import QuantumQueryProblems.GraphCollision.Lower.Tree.Vacuum
import QuantumQueryProblems.GraphCollision.Lower.Tree.LevelCost

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false


/-!
# Charging the empty coefficient to assigned paths
-/

namespace QuantumQueryProblems.GraphCollision.Lower.Tree

open Finset Matrix QuantumQueryComplexity QuantumQueryProblems.GraphCollision
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {k z d : ℕ} {X : Fin k → Type} {A Y : Type} [Fintype A] [DecidableEq A]
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [Fintype Y] [DecidableEq Y]

namespace Design

variable (D : Design A X Y) {p r s : ℝ} {e : D.edges} {y : Path X × Y}

theorem pool_of_weight {i : D.Row e} {h : Fin (k + 1) → ℝ} (hw : D.weights h e i ≠ 0)
    (hh : ∀ l, 0 < h l) {a : A} {t : Path X} {l : Fin (k + 1)}
    (ha : i.1.1 a = some t) (ht : Shared l e.1.2.1 t) :
    a ∈ D.pool (D.anchor e i) l (h l) := by
  classical
  let P := univ.filter fun b => ∃ u, i.1.1 b = some u ∧ Shared l e.1.2.1 u
  have hc : P.card ≤ D.count e i l := (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  have hle := (Nat.cast_le.mpr hc).trans (D.count_lt_of_weight hw l (hh l)).le
  change a ∈ if (P.card : ℝ) ≤ 2 * h l then P else ∅
  rw [ite_eq_left hle]
  exact mem_filter.mpr ⟨mem_univ _,t,ha,ht⟩

theorem forced_cost {i : D.Row e} {h : Fin (k + 1) → ℝ} (hw : D.weights h e i ≠ 0)
    (hh : ∀ l, 0 < h l) (r s μ : ℝ)
    {g : Register X Y} (hg : g ∈ D.rivals e \ D.released e i) :
    bias r s g / (μ + 2) ^ 2 ≤ D.atomCost (D.anchor e i) r s μ h g := by
  obtain ⟨hg',hn⟩ := mem_sdiff.mp hg
  obtain ⟨hr,hne⟩ := (D.mem_rivals _ _).mp hg'
  have hf : D.negative.forced i.1.1 g false := by
    by_contra hh'
    exact hn ((D.mem_released _ _ _).mpr ⟨hr,hne,hh'⟩)
  obtain ⟨a,t,ha,ht⟩ := hf.resolve_left id
  rcases g with ⟨l,P,g⟩ | ⟨u,g⟩
  · have he : pathPrefix e.1.2.1 l = pathPrefix t l := hr.1.symm.trans ht.1
    have hs : Shared l.castSucc e.1.2.1 t := fun j hj => congrFun he ⟨j,hj⟩
    have hm := mem_biUnion.mpr ⟨a,D.pool_of_weight hw hh ha hs,
      show g ∈ D.pick l a from ht.2.1⟩
    exact siteCost_forced (hh l.castSucc) r μ (D.flagged (D.anchor e i) l) hm
  have he : e.1.2.1 = t := hr.1.symm.trans ht.1
  have hs : Shared (Fin.last k) e.1.2.1 t := fun j _ => congrFun he j
  have hm := mem_biUnion.mpr ⟨a,D.pool_of_weight hw hh ha hs,
    show g ∈ D.last a from ht.2.1⟩
  exact siteCost_forced (hh (Fin.last k)) s μ (D.tagged (D.anchor e i)) hm

theorem vacuum_cost (reg : D.Regular z d)
    (hp : 0 ≤ p) (hr : 0 ≤ r) (hr' : r ≤ 1) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (bal : p * (1 - r) ^ (k * (z - 1)) * (1 - s) ^ (d - 1) = s)
    {i : D.Row e} {h : Fin (k + 1) → ℝ} (hw : D.weights h e i ≠ 0)
    (hh : ∀ l, 0 < h l) {μ : ℝ} (hμ : 0 ≤ μ) :
    D.coefficient e i p r s ∅ ^ 2 ≤
      p * (μ + 2) ^ 2 * D.levelCost (D.anchor e i) r s μ h e.1.1 := by
  refine (D.coefficient_empty_sq reg hp hr hr' hs hs' bal e i).trans ?_
  rw [mul_assoc,D.levelCost_eq (e := e)]
  apply mul_le_mul_of_nonneg_left _ hp
  rw [mul_comm, ← div_le_iff₀ (by positivity), sum_div]
  refine (sum_le_sum fun _ hg => D.forced_cost hw hh r s μ hg).trans ?_
  exact sum_le_sum_of_subset_of_nonneg sdiff_subset
    (fun g _ _ => D.atomCost_nonneg _ hr hs μ hh g)

end Design

end

end QuantumQueryProblems.GraphCollision.Lower.Tree
