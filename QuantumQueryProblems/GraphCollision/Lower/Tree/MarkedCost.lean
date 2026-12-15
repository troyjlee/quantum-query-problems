import QuantumQueryProblems.GraphCollision.Lower.Tree.LevelCost

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false


/-!
# Bounding the number of visible markers after release

A flag outside the new set S and still visible after release was already
counted before release. Each flag in S is visible because it lies over a
clean deleted subtree. Terminal markers in S lie outside all these subtrees.
-/

namespace QuantumQueryProblems.GraphCollision.Lower.Tree

open Finset Matrix QuantumQueryComplexity QuantumQueryProblems.GraphCollision
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {k z d : ℕ} {X : Fin k → Type} {A Y : Type} [Fintype A] [DecidableEq A]
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [Fintype Y] [DecidableEq Y]

namespace Design

variable (D : Design A X Y) {p r s : ℝ} {e : D.edges} {y : Path X × Y}

private theorem child_below (t : Path X) (l : Fin k) (g : X l) :
    Below l.castSucc t (child t l g) := by
  let u : Path X := Function.update t l g
  have hu (m : Fin k) (hm : m < l) : u m = t m := Function.update_of_ne hm.ne g t
  refine ⟨u,child_eq.mpr ⟨funext fun m => hu m.1 m.2,?_⟩,le_rfl,fun m hm => (hu m hm).symm⟩
  exact Function.update_self l g t

theorem flagged_card {i : D.Row e} {S : Finset (Register X Y)}
    (hS : S ⊆ D.released e i) (l : Fin k) :
    (D.flagged (D.emit e i S) l).card ≤ D.count e i l.castSucc + S.card := by
  classical
  let t := e.1.2.1
  let U := univ.filter fun g : Node X => i.1.2 (.inl g) = true ∧ Below l.castSucc t g ∧
    ∀ u : Path X × Y, Through u.1 g → i.1.2 (.inr u) = false
  have hc : U.card ≤ D.count e i l.castSucc := Nat.le_add_left _ _
  have hsub : (D.flagged (D.emit e i S) l).map (siblingSlot t l) ⊆
      U.map Function.Embedding.inl ∪ S := by
    intro w hw
    obtain ⟨g,hg,rfl⟩ := mem_map.mp hw
    obtain ⟨h1,h2⟩ := (mem_filter.mp hg).2
    by_cases hn : Sum.inl (child t l g) ∈ S
    · exact mem_union_right _ hn
    refine mem_union_left _ (mem_map.mpr ⟨child t l g,mem_filter.mpr
      ⟨mem_univ _,?_,child_below t l g,?_⟩,rfl⟩)
    · rw [D.emit_marker hS,ite_eq_right hn] at h1
      exact h1
    intro u hu
    have hh := h2 u hu
    rw [D.emit_marker hS] at hh
    split at hh
    · contradiction
    exact hh
  have hh := (card_le_card hsub).trans (card_union_le _ _)
  rw [card_map,card_map] at hh
  exact hh.trans (Nat.add_le_add_right hc _)

theorem tagged_card {i : D.Row e} {S : Finset (Register X Y)}
    (hS : S ⊆ D.released e i) :
    (D.tagged (D.emit e i S)).card ≤ D.count e i (Fin.last k) + S.card := by
  classical
  let t := e.1.2.1
  let T := univ.filter fun u : Path X × Y => i.1.2 (.inr u) = true ∧ Shared (Fin.last k) t u.1
  have hc : T.card ≤ D.count e i (Fin.last k) :=
    (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  have hsub : (D.tagged (D.emit e i S)).map (terminalSlot t) ⊆
      T.map Function.Embedding.inr ∪ S := by
    intro w hw
    obtain ⟨g,hg,rfl⟩ := mem_map.mp hw
    have hh := (mem_filter.mp hg).2
    by_cases hn : Sum.inr (t,g) ∈ S
    · exact mem_union_right _ hn
    rw [D.emit_marker hS,ite_eq_right hn] at hh
    exact mem_union_left _ (mem_map.mpr ⟨(t,g),
      mem_filter.mpr ⟨mem_univ _,hh,fun _ _ => rfl⟩,rfl⟩)
  have hh := (card_le_card hsub).trans (card_union_le _ _)
  rw [card_map,card_map] at hh
  exact hh.trans (Nat.add_le_add_right hc _)

theorem flagged_of_mem {i : D.Row e} {S : Finset (Register X Y)}
    (hc : D.Clean e i) (hS : S ⊆ D.released e i) {l : Fin k} {g : X l}
    (hg : Sum.inl (child e.1.2.1 l g) ∈ S) : g ∈ D.flagged (D.emit e i S) l := by
  classical
  have hr := ((D.mem_released _ _ _).mp (hS hg)).1
  have hne : g ≠ e.1.2.1 l := of_decide_eq_false hr.2.2.symm
  refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩
  · rw [D.emit_marker hS,ite_eq_left hg]
  intro u hu
  have he : pathPrefix u.1 l = pathPrefix e.1.2.1 l ∧ u.1 l = g := child_eq.mp hu
  have hd : D.Deleted e u.1 :=
    ⟨l,he.1,he.2.symm ▸ hr.2.1,he.2 ▸ hne⟩
  have hn : Sum.inr u ∉ S := by
    intro hh
    have ht : u.1 = e.1.2.1 := ((D.mem_released _ _ _).mp (hS hh)).1.1
    exact hne (he.2.symm.trans (congrFun ht l))
  rw [D.emit_marker hS,ite_eq_right hn,hc u hd]

theorem marker_cost (hr : 0 ≤ r) (hs : 0 ≤ s) (μ : ℝ)
    {i : D.Row e} {h : Fin (k + 1) → ℝ} (hw : D.weights h e i ≠ 0)
    (hh : ∀ l, 0 < h l) {S : Finset (Register X Y)} (hS : S ⊆ D.released e i)
    (hne : S ≠ ∅) :
    1 / (1 + (S.card : ℝ)) ≤ D.levelCost (D.emit e i S) r s μ h e.1.1 := by
  obtain ⟨w,hw'⟩ := nonempty_iff_ne_empty.mpr hne
  have hmem := D.released_subset e i (hS hw')
  rw [D.levelCost_eq (e := e)]
  refine le_trans ?_ (single_le_sum (f := D.atomCost (D.emit e i S) r s μ h)
    (fun g _ => D.atomCost_nonneg _ hr hs μ hh g) hmem)
  rcases mem_union.mp hmem with ha | hb
  · obtain ⟨l,_,hg⟩ := mem_biUnion.mp ha
    obtain ⟨g,_,rfl⟩ := mem_map.mp hg
    have hf := D.flagged_of_mem (D.clean_of_weight hw) hS
      (g := g) (l := l) hw'
    have hle : ((D.flagged (D.emit e i S) l).card : ℝ) ≤ 2 * h l.castSucc + S.card := by
      apply (Nat.cast_le.mpr (D.flagged_card hS l)).trans
      rw [Nat.cast_add]
      exact add_le_add_left (D.count_lt_of_weight hw _ (hh _)).le _
    exact siteCost_marked hr (hh _) μ _ hf (by positivity) hle
  obtain ⟨g,_,rfl⟩ := mem_map.mp hb
  have ht : g ∈ D.tagged (D.emit e i S) := by
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [D.emit_marker hS, ite_eq_left (show Sum.inr (e.1.2.1,g) ∈ S from hw')]
  have hle : ((D.tagged (D.emit e i S)).card : ℝ) ≤ 2 * h (Fin.last k) + S.card := by
    apply (Nat.cast_le.mpr (D.tagged_card hS)).trans
    rw [Nat.cast_add]
    exact add_le_add_left (D.count_lt_of_weight hw _ (hh _)).le _
  exact siteCost_marked hs (hh _) μ _ ht (by positivity) hle

end Design

end

end QuantumQueryProblems.GraphCollision.Lower.Tree
