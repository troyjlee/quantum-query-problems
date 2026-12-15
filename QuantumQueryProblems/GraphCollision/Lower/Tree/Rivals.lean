import QuantumQueryProblems.GraphCollision.Lower.Tree.LabelExpansion

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false


/-!
# Sibling and label registers at one planted edge
-/

namespace QuantumQueryProblems.GraphCollision.Lower.Tree

open Finset Matrix QuantumQueryComplexity QuantumQueryProblems.GraphCollision
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {k z d : ℕ} {X : Fin k → Type} {A Y : Type} [Fintype A] [DecidableEq A]
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [Fintype Y] [DecidableEq Y]

namespace Design

variable (D : Design A X Y) {p r s : ℝ} {e : D.edges} {y : Path X × Y}

def siblingSlot (t : Path X) (i : Fin k) : X i ↪ Register X Y where
  toFun g := .inl (child t i g)
  inj' := by
    intro g g' h
    simpa [child] using h

def terminalSlot (t : Path X) : Y ↪ Register X Y where
  toFun g := .inr (t,g)
  inj' := by
    intro g g' h
    simpa using h

def siblings (e : D.edges) (i : Fin k) : Finset (Register X Y) :=
  ((D.pick i e.1.1).erase (e.1.2.1 i)).map (siblingSlot e.1.2.1 i)

def others (e : D.edges) : Finset (Register X Y) :=
  ((D.last e.1.1).erase e.1.2.2).map (terminalSlot e.1.2.1)

def rivals (e : D.edges) : Finset (Register X Y) :=
  (univ.biUnion (D.siblings e)) ∪ D.others e

theorem mem_rivals (e : D.edges) (h : Register X Y) :
    h ∈ D.rivals e ↔ D.req e.1.1 e.1.2.1 h false ∧ h ≠ .inr e.1.2 := by
  rw [rivals, mem_union, mem_biUnion]
  constructor
  · rintro (⟨i,_,hi⟩|hi)
    · obtain ⟨g,hg,rfl⟩ := mem_map.mp hi
      exact ⟨⟨rfl,(mem_erase.mp hg).2,by simp [(mem_erase.mp hg).1]⟩,by simp [siblingSlot]⟩
    obtain ⟨g,hg,rfl⟩ := mem_map.mp hi
    exact ⟨⟨rfl,(mem_erase.mp hg).2,rfl⟩,
      fun he => (mem_erase.mp hg).1 (congrArg Prod.snd (Sum.inr.inj he))⟩
  · rintro ⟨hr,hne⟩
    rcases h with ⟨i,P,g⟩ | ⟨t,g⟩
    · obtain ⟨rfl,hg,hg'⟩ := hr
      exact .inl ⟨i,mem_univ _, mem_map.mpr
        ⟨g,mem_erase.mpr ⟨by simpa using hg'.symm,hg⟩,rfl⟩⟩
    obtain ⟨ht,hg,_⟩ := hr
    change t = e.1.2.1 at ht
    subst t
    exact .inr (mem_map.mpr ⟨g,mem_erase.mpr ⟨fun he => hne (by rw [he]),hg⟩,rfl⟩)

theorem released_subset (e : D.edges) (j : D.Row e) : D.released e j ⊆ D.rivals e := by
  intro h hh
  obtain ⟨hr,hn,_⟩ := (D.mem_released _ _ _).mp hh
  exact (D.mem_rivals _ _).mpr ⟨hr,hn⟩

theorem siblings_disjoint (e : D.edges) :
    Set.PairwiseDisjoint (↑(univ : Finset (Fin k))) (D.siblings e) := by
  intro i _ j _ hij
  rw [Function.onFun, disjoint_left]
  intro h hi hj
  obtain ⟨g,_,rfl⟩ := mem_map.mp hi
  obtain ⟨g',_,he⟩ := mem_map.mp hj
  exact hij (congrArg Sigma.fst (Sum.inl.inj he.symm))

theorem others_disjoint (e : D.edges) : Disjoint (univ.biUnion (D.siblings e)) (D.others e) := by
  rw [disjoint_left]
  intro h hi hj
  obtain ⟨i,_,hh⟩ := mem_biUnion.mp hi
  obtain ⟨g,_,rfl⟩ := mem_map.mp hh
  obtain ⟨g',_,he⟩ := mem_map.mp hj
  cases he

theorem prod_rivals (reg : D.Regular z d) (e : D.edges) (r s : ℝ) :
    ∏ h ∈ D.rivals e, (1 - bias r s h) =
      (1-r) ^ (k * (z-1)) * (1-s) ^ (d-1) := by
  rw [rivals, prod_union (D.others_disjoint e), prod_biUnion (D.siblings_disjoint e)]
  have h1 (i : Fin k) : ∏ h ∈ D.siblings e i, (1 - bias r s h) = (1-r) ^ (z-1) := by
    rw [siblings, prod_map]
    change ∏ _ ∈ (D.pick i e.1.1).erase (e.1.2.1 i), (1-r) = _
    rw [prod_const, card_erase_of_mem ((D.edge_hit e).1 i), reg.1]
  simp only [h1,prod_const,card_univ,Fintype.card_fin, others, prod_map]
  change _ * (∏ _ ∈ (D.last e.1.1).erase e.1.2.2, (1-s)) = _
  rw [prod_const, card_erase_of_mem (D.edge_hit e).2, reg.2, Nat.mul_comm k, pow_mul]

theorem sum_rivals (e : D.edges) (f : Register X Y → ℝ) :
    ∑ h ∈ D.rivals e, f h =
      (∑ i : Fin k, ∑ g ∈ (D.pick i e.1.1).erase (e.1.2.1 i),
        f (.inl (child e.1.2.1 i g))) +
      ∑ g ∈ (D.last e.1.1).erase e.1.2.2, f (.inr (e.1.2.1,g)) := by
  rw [rivals, sum_union (D.others_disjoint e), sum_biUnion (D.siblings_disjoint e)]
  simp only [siblings,others,sum_map]
  rfl

theorem bias_nonneg (hr : 0 ≤ r) (hs : 0 ≤ s) (h : Register X Y) :
    0 ≤ bias r s h := by cases h <;> first | exact hr | exact hs

theorem bias_le_one (hr : r ≤ 1) (hs : s ≤ 1) (h : Register X Y) :
    bias r s h ≤ 1 := by cases h <;> first | exact hr | exact hs

theorem released_mean (reg : D.Regular z d) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (e : D.edges) (j : D.Row e) :
    ∑ h ∈ D.released e j, bias r s h ≤ k*z*r + d*s := by
  refine (sum_le_sum_of_subset_of_nonneg (D.released_subset e j)
    (fun h _ _ => bias_nonneg hr hs h)).trans ?_
  rw [D.sum_rivals]
  simp only [bias, Sum.elim_inl, Sum.elim_inr, sum_const, nsmul_eq_mul,
    card_erase_of_mem ((D.edge_hit e).1 _), card_erase_of_mem (D.edge_hit e).2,
    reg.1,reg.2,card_univ,Fintype.card_fin]
  rw [mul_assoc]
  gcongr <;> omega

end Design

end

end QuantumQueryProblems.GraphCollision.Lower.Tree
