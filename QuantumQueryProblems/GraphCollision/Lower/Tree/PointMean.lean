import QuantumQueryProblems.GraphCollision.Lower.Tree.Rivals
import QuantumQueryProblems.GraphCollision.Lower.Tree.CountChange

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false


/-!
# Second moment of a released point at each positive prefix
-/

namespace QuantumQueryProblems.GraphCollision.Lower.Tree

open Finset Matrix QuantumQueryComplexity QuantumQueryProblems.GraphCollision
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {k z d : ℕ} {X : Fin k → Type} {A Y : Type} [Fintype A] [DecidableEq A]
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [Fintype Y] [DecidableEq Y]

namespace Design

variable (D : Design A X Y) {p r s : ℝ} {e : D.edges} {y : Path X × Y}

variable {a : A} {t : Path X}

theorem fresh_bias (reg : D.Regular z d) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (j : (D.positive e).Sector a t) :
    ∑ g ∈ (D.positive e).fresh a j.1, bias r s g ≤ (k : ℝ) * z * r + d * s := by
  let L (i : Fin k) := (D.pick i a).map (siblingSlot t i (Y := Y))
  let U := (D.last a).map (terminalSlot t)
  have hsub : (D.positive e).fresh a j.1 ⊆ univ.biUnion L ∪ U := by
    intro g hg
    have hr := (D.positive e).fresh_demand j hg
    rcases g with ⟨i,P,g⟩ | ⟨u,g⟩
    · obtain ⟨rfl,hm,_⟩ := hr
      exact mem_union_left _ (mem_biUnion.mpr ⟨i,mem_univ _,mem_map.mpr ⟨g,hm,rfl⟩⟩)
    have hu : u = t := hr.1
    subst u
    exact mem_union_right _ (mem_map.mpr ⟨g,hr.2.1,rfl⟩)
  have hd : Disjoint (univ.biUnion L) U := by
    rw [disjoint_left]
    intro g hg hu
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hg
    obtain ⟨w,_,rfl⟩ := mem_map.mp hi
    obtain ⟨w',_,he⟩ := mem_map.mp hu
    cases he
  have hl : Set.PairwiseDisjoint (↑(univ : Finset (Fin k))) L := by
    intro i _ m _ him
    rw [Function.onFun,disjoint_left]
    intro g hi hm
    obtain ⟨w,_,rfl⟩ := mem_map.mp hi
    obtain ⟨w',_,he⟩ := mem_map.mp hm
    exact him (congrArg Sigma.fst (Sum.inl.inj he.symm))
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun g _ _ => bias_nonneg hr hs g)).trans ?_
  rw [sum_union hd,sum_biUnion hl]
  simp only [L,U,sum_map]
  change (∑ i, ∑ _ ∈ D.pick i a, r) + (∑ _ ∈ D.last a, s) ≤ _
  simp [reg.1,reg.2,mul_assoc]

theorem active_fresh (j : (D.positive e).Sector a t) :
    (((D.positive e).fresh a j.1).filter fun g =>
      (D.positive e).forcedValue j.1 g = true).card ≤ k := by
  let C : Finset (Register X Y) := univ.image fun i => Sum.inl (child t i (t i))
  have hc : C.card ≤ k := card_image_le.trans (by simp)
  refine le_trans (card_le_card ?_) hc
  intro g hg
  obtain ⟨hg,ht⟩ := mem_filter.mp hg
  have hd := (D.positive e).fresh_demand j hg
  rw [ht] at hd
  rcases g with ⟨i,P,g⟩ | y
  · obtain ⟨rfl,_,he⟩ := hd
    have h : g = t i := of_decide_eq_true he.symm
    subst g
    exact mem_image.mpr ⟨i,mem_univ _,rfl⟩
  exact (Bool.false_ne_true hd.2.2.symm).elim

theorem pointMap_mean (reg : D.Regular z d) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (j : (D.positive e).Sector a t) :
    ((D.positive e).pointMap a t (bias r s) (bias_nonneg hr hs) (bias_le_one hr' hs')).mean j ≤
      (k : ℝ) + (k * z * r + d * s) := by
  let C (g : Register X Y) := (D.positive e).forcedValue j.1 g
  calc
    _ ≤ ∑ g ∈ (D.positive e).fresh a j.1, ((if C g then 1 else 0) + bias r s g) := by
      refine sum_le_sum fun g _ => ?_
      change rot (bias r s g) true (C g) ^ 2 ≤ _
      have hq := bias_nonneg hr hs (X := X) (Y := Y) g
      cases C g
      · simp [rot,Real.sq_sqrt hq]
      simp only [rot,ite_true,Real.sq_sqrt (sub_nonneg.mpr (bias_le_one hr' hs' g))]
      linarith
    _ ≤ _ := by
      rw [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
      exact add_le_add (Nat.cast_le.mpr (D.active_fresh j)) (D.fresh_bias reg hr hs j)

theorem pointMap_moment (reg : D.Regular z d) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (e : D.edges) (a : A) (t : Path X) (l : Fin (k + 1)) :
    SecondMoment
      ((D.positive e).pointMap a t (bias r s) (bias_nonneg hr hs) (bias_le_one hr' hs')).mat
      (fun i => D.count e i l) (fun j => D.count e j.1 l)
      ((1 + (k : ℝ)) + ((k : ℝ) + (k * z * r + d * s)) + 1) := by
  apply Expansion.second_moment _ (by positivity) (D.pointMap_mean reg hr hr' hs hs')
  exact fun j _ hS => D.release_count l j hS

end Design

end

end QuantumQueryProblems.GraphCollision.Lower.Tree
