import QuantumQueryProblems.GraphCollision.Lower.Tree.Removal

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Collision multiplicity for a queried point on the planted label

Fix the negative basis column before projecting onto the mark at u. For
each path of u the count of assigned points on that path is at most 2h+1.
Each possible planted point is different from u and contributes at most
the design's bound on the number of common terminal labels.
-/

namespace QuantumQueryProblems.GraphCollision.Lower.Tree

open Finset Matrix QuantumQueryComplexity QuantumQueryProblems.GraphCollision
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {k z d : ℕ} {X : Fin k → Type} {A Y : Type} [Fintype A] [DecidableEq A]
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [Fintype Y] [DecidableEq Y]

namespace Design

variable (D : Design A X Y) {e : D.edges}

/-- Inputs actually used by a removal block. -/
def removalSupport (u : A) (h : Fin (k + 1) → ℝ) (e : D.edges) : Finset D.Col := by
  classical
  exact univ.filter fun j => e.1.1 ≠ u ∧ D.Hit u e.1.2 ∧
    ∃ i : D.Row e, D.weights h e i ≠ 0 ∧ D.extend i = j

theorem mem_removalSupport (u : A) (h : Fin (k + 1) → ℝ) (e : D.edges) (j : D.Col) :
    j ∈ D.removalSupport u h e ↔ e.1.1 ≠ u ∧ D.Hit u e.1.2 ∧
      ∃ i : D.Row e, D.weights h e i ≠ 0 ∧ D.extend i = j := by
  simp [removalSupport]

def assigned (j : D.Col) (t : Path X) : Finset A := univ.filter fun a => j.1.1 a = some t

theorem assigned_extend (i : D.Row e) :
    (D.assigned (D.extend i) e.1.2.1).card ≤ D.count e i (Fin.last k) + 1 := by
  classical
  let S := univ.filter fun a => ∃ t, i.1.1 a = some t ∧ Shared (Fin.last k) e.1.2.1 t
  have hsub : D.assigned (D.extend i) e.1.2.1 ⊆ insert e.1.1 S := by
    intro a ha
    by_cases he : a = e.1.1
    · exact mem_insert.mpr (.inl he)
    apply mem_insert_of_mem
    refine mem_filter.mpr ⟨mem_univ _,e.1.2.1,?_,fun _ _ => rfl⟩
    simpa only [D.extend_off i he] using (mem_filter.mp ha).2
  have hs : S.card ≤ D.count e i (Fin.last k) :=
    (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  exact (card_le_card hsub).trans ((card_insert_le _ _).trans (Nat.add_le_add_right hs _))

def candidates (j : D.Col) (u : A) (H : ℝ) (t : Path X) : Finset A :=
  if ((D.assigned j t).card : ℝ) ≤ 2 * H + 1 then (D.assigned j t).erase u else ∅

theorem card_candidates (j : D.Col) (u : A) {H : ℝ} (hH : 0 < H) (t : Path X) :
    ((D.candidates j u H t).card : ℝ) ≤ 2 * H + 1 := by
  rw [candidates]
  split
  · next h => exact (Nat.cast_le.mpr (card_le_card (erase_subset _ _))).trans h
  simp only [card_empty, Nat.cast_zero]
  positivity

theorem candidate_ne {j : D.Col} {u a : A} {H : ℝ} {t : Path X}
    (ha : a ∈ D.candidates j u H t) : a ≠ u := by
  by_cases hb : ((D.assigned j t).card : ℝ) ≤ 2 * H + 1
  · rw [candidates, ite_eq_left hb] at ha
    exact (mem_erase.mp ha).1
  simp [candidates,hb] at ha

/-- A convenient common codomain for all proposed edges in the counting argument. -/
def encode (a : A) (t : Path X) : Y ↪ A × (Path X × Y) :=
  ⟨fun g => (a,t,g), fun _ _ he => congrArg (fun w => w.2.2) he⟩

theorem removal_count (reg : D.Regular z d) (sp : D.Sparse z d)
    (u : A) (h : Fin (k + 1) → ℝ) (hh : 0 < h (Fin.last k)) (j : D.Col) :
    ((univ.filter fun e => j ∈ D.removalSupport u h e).card : ℝ) ≤
      (z : ℝ) ^ k * ((2 * h (Fin.last k) + 1) * (2 * (d : ℝ) ^ 2 / Fintype.card Y)) := by
  let S := univ.filter fun e => j ∈ D.removalSupport u h e
  let L (t : Path X) (a : A) := (D.last a ∩ D.last u).map (encode a t)
  let C := D.candidates j u (h (Fin.last k))
  have hsub : S.map (Function.Embedding.subtype (fun e => e ∈ D.edges)) ⊆
      (D.paths u).biUnion fun t => (C t).biUnion (L t) := by
    intro x hx
    obtain ⟨e,he,rfl⟩ := mem_map.mp hx
    obtain ⟨hne,hu,i,hi,heq⟩ := (D.mem_removalSupport _ _ _ _).mp (mem_filter.mp he).2
    have hbound : ((D.assigned j e.1.2.1).card : ℝ) ≤ 2 * h (Fin.last k) + 1 := by
      rw [← heq]
      have ht := D.count_lt_of_weight hi _ hh
      have hm := D.assigned_extend i
      exact (Nat.cast_le.mpr hm).trans (by push_cast; linarith)
    have hc : e.1.1 ∈ C e.1.2.1 := by
      unfold C candidates
      rw [ite_eq_left hbound]
      refine mem_erase.mpr ⟨hne, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
      rw [← heq]
      exact D.extend_at i
    exact mem_biUnion.mpr ⟨_,(D.mem_paths _ _).mpr hu.1,
      mem_biUnion.mpr ⟨_,hc,mem_map.mpr ⟨e.1.2.2,mem_inter.mpr ⟨(D.edge_hit e).2,hu.2⟩,rfl⟩⟩⟩
  have bound (t : Path X) :
      (((C t).biUnion (L t)).card : ℝ) ≤
        (2 * h (Fin.last k) + 1) * (2 * (d : ℝ) ^ 2 / Fintype.card Y) := by
    calc
      _ ≤ ∑ a ∈ C t, ((L t a).card : ℝ) := by exact_mod_cast card_biUnion_le
      _ ≤ ∑ _a ∈ C t, 2 * (d : ℝ) ^ 2 / Fintype.card Y := by
        refine sum_le_sum fun a ha => ?_
        rw [show L t a = _ from rfl, card_map]
        exact sp.overlap _ _ (D.candidate_ne ha)
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (D.card_candidates j u hh t) (by positivity)
  have h1 := (card_le_card hsub).trans card_biUnion_le
  rw [card_map] at h1
  refine (Nat.cast_le.mpr h1).trans ?_
  rw [Nat.cast_sum]
  refine (sum_le_sum fun t _ => bound t).trans ?_
  rw [sum_const, nsmul_eq_mul, reg.card_paths, Nat.cast_pow]

end Design

end

end QuantumQueryProblems.GraphCollision.Lower.Tree
