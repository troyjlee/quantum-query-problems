import QuantumQueryProblems.GraphCollision.Lower.Tree.DirectSupport
import QuantumQueryProblems.GraphCollision.Lower.Tree.SharedSibling

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Counting planted edges read through a shared sibling

The selected sibling can be encoded by a path of the queried vertex.
For a fixed path and level, first count the possible terminal markers.
At each marker only a small fraction of incident points select that sibling.
-/

namespace QuantumQueryProblems.GraphCollision.Lower.Tree

open Finset Matrix QuantumQueryComplexity QuantumQueryProblems.GraphCollision
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {E I J : Type}

lemma cover_card_real (S : Finset E) (I₀ : Finset I) (f : I → Finset E)
    (hs : ∀ e ∈ S, ∃ i ∈ I₀, e ∈ f i) (b : I → ℝ)
    (hb : ∀ i ∈ I₀, ((f i).card : ℝ) ≤ b i) : (S.card : ℝ) ≤ ∑ i ∈ I₀, b i := by
  classical
  have hh : S ⊆ I₀.biUnion f := fun e he => mem_biUnion.mpr (hs e he)
  have h := (card_le_card hh).trans card_biUnion_le
  exact (Nat.cast_le.mpr h).trans (by rw [Nat.cast_sum]; exact sum_le_sum hb)

lemma cover_card_const (S : Finset E) (I₀ : Finset I) (f : I → Finset E)
    (hs : ∀ e ∈ S, ∃ i ∈ I₀, e ∈ f i) {b : ℝ}
    (hb : ∀ i ∈ I₀, ((f i).card : ℝ) ≤ b) :
    (S.card : ℝ) ≤ I₀.card * b := by
  simpa using cover_card_real S I₀ f hs (fun _ => b) hb

variable {k z d : ℕ} {X : Fin k → Type} {A Y : Type} [Fintype A] [DecidableEq A]
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [Fintype Y] [DecidableEq Y]

namespace Design

variable (D : Design A X Y)

variable {p r s : ℝ} {e : D.edges} {v : A ⊕ (Path X × Y)}
  {h : Fin (k + 1) → ℝ} {j : D.Col}

lemma covered_edges (S : Finset D.edges) (L : Finset (Path X × Y))
    (F : (Path X × Y) → Finset A)
    (hs : ∀ e ∈ S, e.1.2 ∈ L ∧ e.1.1 ∈ F e.1.2) {b : ℝ}
    (hb : ∀ y ∈ L, ((F y).card : ℝ) ≤ b) :
    (S.card : ℝ) ≤ L.card * b := by
  let f (y : Path X × Y) := (F y).map
    (⟨fun a => (a, y), fun _ _ h => congrArg Prod.fst h⟩ : A ↪ A × (Path X × Y))
  let u := Function.Embedding.subtype (fun e => e ∈ D.edges)
  rw [← card_map (f := u) (s := S)]
  refine cover_card_const _ L f ?_ ?_
  · intro x hx
    obtain ⟨e, he, rfl⟩ := mem_map.mp hx
    exact ⟨_,(hs e he).1,mem_map.mpr ⟨_,(hs e he).2,rfl⟩⟩
  intro y hy
  rw [show f y = _ from rfl, card_map]
  exact hb y hy

def sideAt (t : Path X) (i : Fin k) (e : D.edges) : Prop :=
  Shared i.castSucc t e.1.2.1 ∧ t i ≠ e.1.2.1 i ∧ t i ∈ D.pick i e.1.1

def SideCase (v : A ⊕ (Path X × Y)) (e : D.edges) : Prop :=
  ∃ t ∈ D.queryPaths v, ∃ i : Fin k, D.sideAt t i e

lemma side_point (reg : D.Regular z d) (hz : 1 ≤ z) {u : A} (ha : D.sharedSibling u e) :
    D.SideCase (.inl u) e := by
  obtain ⟨i, ht, g, hn, hu, hg⟩ := ha
  obtain ⟨w, hw⟩ := card_pos.mp ((show 0 < z ^ k by positivity).trans_eq (reg.card_paths u).symm)
  let t : Path X := fun l => if l.val < i.val then e.1.2.1 l else w l
  let t' := Function.update t i g
  refine ⟨t', (D.mem_paths u t').mpr ?_, i, ?_, ?_, ?_⟩
  · intro l
    by_cases hli : l = i
    · subst l; simpa [t'] using hu
    rw [show t' l = t l from Function.update_of_ne hli _ _]
    unfold t
    split_ifs <;> first | exact ht _ ‹_› | exact (D.mem_paths _ _).mp hw l
  · intro l hl
    have hli : l ≠ i := fun he => by subst l; exact lt_irrefl _ hl
    rw [show t' l = t l from Function.update_of_ne hli _ _]
    exact ite_eq_left hl
  · simpa [t'] using hn
  simpa [t'] using hg

lemma side_label {x : Path X × Y} (ha : D.Deleted e x.1) : D.SideCase (.inr x) e := by
  obtain ⟨i, he, hg, hn⟩ := ha
  exact ⟨x.1,mem_singleton_self _,i,fun l hl => congrFun he ⟨l,hl⟩,hn,hg⟩

lemma read_marker (hp : 0 ≤ p) (hp' : p ≤ 1) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (hh : ∀ i, 0 < h i)
    (he : e ∈ D.reading p r s h v j) (i : Fin (k + 1)) (t : Path X) (ht : Shared i t e.1.2.1) :
    e.1.2 ∈ D.possible v j i t (h i) := by
  classical
  obtain ⟨w, hw⟩ := (mem_filter.mp he).2
  exact D.direct_target hp hp' hr hr' hs hs' h hw i (hh i) t ht

open Classical in
lemma side_count (reg : D.Regular z d) (sp : D.Sparse z d) (hz : 1 ≤ z)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hr : 0 ≤ r) (hr' : r ≤ 1) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hh : ∀ i, 0 < h i) (v : A ⊕ (Path X × Y)) (j : D.Col) :
    (((D.reading p r s h v j).filter (D.SideCase v)).card : ℝ) ≤
      (z : ℝ) ^ k * ∑ i : Fin k, (4 * h i.castSucc + 1) *
        (2 * ((z : ℝ) ^ k * d) * z / Fintype.card (X i)) := by
  let S := D.reading p r s h v j
  let b (i : Fin k) := 2 * ((z : ℝ) ^ k * d) * z / Fintype.card (X i)
  have hb (i : Fin k) : 0 ≤ b i := by unfold b; positivity
  have hc (i : Fin k) : 0 ≤ 4 * h i.castSucc + 1 := by have := hh i.castSucc; positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (show ((D.queryPaths v).card : ℝ) ≤ (z : ℝ)^k by exact_mod_cast D.queryPaths_le reg hz v)
    (sum_nonneg fun i _ => mul_nonneg (hc i) (hb i)))
  refine cover_card_const _ _ (fun t => S.filter (fun e => ∃ i, D.sideAt t i e)) ?_ ?_
  · intro e he
    obtain ⟨he,t,ht,hi⟩ := mem_filter.mp he
    exact ⟨t,ht,mem_filter.mpr ⟨he,hi⟩⟩
  intro t _
  refine cover_card_real _ _ (fun i => S.filter (D.sideAt t i)) ?_ _ ?_
  · intro e he
    obtain ⟨he,i,hi⟩ := mem_filter.mp he
    exact ⟨i,mem_univ _,mem_filter.mpr ⟨he,hi⟩⟩
  intro i _
  let L := D.possible v j i.castSucc t (h i.castSucc)
  let F (y : Path X × Y) := (D.points y).filter (fun a => t i ≠ y.1 i ∧ t i ∈ D.pick i a)
  have hl : (L.card : ℝ) ≤ 4 * h i.castSucc + 1 :=
    (D.possible_le _ _ _ _ (hh _)).trans (by linarith [hh i.castSucc])
  refine le_trans (D.covered_edges _ L F ?_ ?_) (mul_le_mul_of_nonneg_right hl (hb i))
  · intro e he
    obtain ⟨he,ha⟩ := mem_filter.mp he
    exact ⟨D.read_marker hp hp' hr hr' hs hs' hh he _ _ ha.1,
      mem_filter.mpr ⟨(D.mem_points _ _).mpr (D.edge_hit e),ha.2⟩⟩
  intro y _
  by_cases hn : t i = y.1 i
  · simpa [F,hn] using hb i
  simpa [F,hn] using sp.sibling y i (t i) hn

end Design

end
end QuantumQueryProblems.GraphCollision.Lower.Tree
